import Facts.Apart
import ReactDom.Server

/-!
# React's functions on a server give `html`

The second half of the theorem about React (spec 031 DEC-3): what the functions of `ReactDom/Server.lean` write for a tree is `html` of it. Nothing here knows JavaScript.
-/

namespace ReactDom.Server

open EcmaEngine

/-! ## Values -/

/-- An attribute's value as React has it. -/
inductive Of : Node → Value → Prop where
  | undefined : Of .undefined .nothing
  | null : Of .null .nothing
  | bool (b : Bool) : Of (.bool b) (.bool b)
  | text (s : Units) : Of (.text s) (.text s)
  | number (x : Binary64) : Of (.number x) (.number x)
  | code : Of .code .code

theorem of_value {n : Node} {v : Value} (h : n.value? = some v) : Of n v := by
  cases n <;> cases h <;> constructor

theorem Of.truthy {n : Node} {v : Value} (h : Of n v) : isTruthy n = v.isTrue := by cases h <;> rfl

/-- What has been written is the text so far, and the rest behind it. -/
theorem textOf_append (a b : Chunks) : textOf (a ++ b) = textOf a ++ textOf b := List.flatten_append

theorem text_written {target : Chunks} {name s : Units} : textOf (target ++ [(" " : Units), name, ("=\"" : Units), escape s, ("\"" : Units)]) = textOf target ++ written name s := by
  rw [textOf_append]; simp [textOf, written, List.append_assoc]

theorem text_empty {target : Chunks} {name : Units} : textOf (pushEmpty target name) = textOf target ++ written name [] := by
  unfold pushEmpty
  rw [textOf_append]
  have : (("=\"" : Units) ++ (escape [] ++ ("\"" : Units))) = ("=\"\"" : Units) := rfl
  simp only [textOf, written, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc, this]

/-- A number has no character that is escaped. -/
def PlainNumbers : Prop := ∀ x : Binary64, escape (numberText x) = numberText x

/-- What is written for a value that isn't an object, a function or a Symbol. -/
theorem pushWritten_is (plain : PlainNumbers) {target : Chunks} {name : Units} {n : Node} {v : Value} (h : Of n v) {s : Units} (hs : v.anyText? = some s) :
    ∃ target', pushWritten target name n = some target' ∧ textOf target' = textOf target ++ written name s := by
  cases h with
  | undefined | null | code => cases hs
  | bool b =>
    cases hs
    refine ⟨_, rfl, ?_⟩
    have same : escape (if b then ("true" : Units) else ("false" : Units)) = (if b then ("true" : Units) else ("false" : Units)) := by cases b <;> rfl
    rw [← text_written, same]
  | text s => cases hs; exact ⟨_, rfl, text_written⟩
  | number x =>
    cases hs
    refine ⟨_, rfl, ?_⟩
    rw [← text_written, plain x]

/-- `pushStringAttribute` writes a text or a Number, and nothing for the others. -/
theorem pushStringAttribute_is (plain : PlainNumbers) {target : Chunks} {name : Units} {n : Node} {v : Value} (h : Of n v) (some_ : isNullish n = false) :
    ∃ target', pushStringAttribute target name n = some target' ∧ textOf target' = textOf target ++ writtenIf name v.text? := by
  cases h with
  | undefined | null => cases some_
  | bool b => exact ⟨_, rfl, (List.append_nil _).symm⟩
  | code => exact ⟨_, rfl, (List.append_nil _).symm⟩
  | text s => exact pushWritten_is plain (.text s) rfl
  | number x => exact pushWritten_is plain (.number x) rfl

theorem pushBooleanAttribute_is {target : Chunks} {name : Units} {n : Node} {v : Value} (h : Of n v) :
    textOf (pushBooleanAttribute target name n) = textOf target ++ flagText name v := by
  unfold pushBooleanAttribute flagText
  rw [h.truthy]
  cases h with
  | undefined | null | code => simp [isNoCode, Value.isTrue, Value.isCode]
  | bool b => cases b <;> simp [isNoCode, Value.isTrue, Value.isCode, text_empty]
  | text s => cases hs : Value.isTrue (.text s) <;> simp [isNoCode, Value.isCode, text_empty]
  | number x => cases hs : Value.isTrue (.number x) <;> simp [isNoCode, Value.isCode, text_empty]

/-! ## Attributes -/

/-- What the names say that React has looked at: of each one whether it's safe. -/
def NamesRight (names : List (Units × Bool)) : Prop := ∀ name b, names.lookup name = some b → b = isSafeName name

theorem isAttributeNameSafe_is {names : List (Units × Bool)} (h : NamesRight names) (name : Units) :
    (isAttributeNameSafe names name).1 = isSafeName name ∧ NamesRight (isAttributeNameSafe names name).2 := by
  unfold isAttributeNameSafe
  split
  · next b hb => exact ⟨h _ _ hb, h⟩
  · refine ⟨rfl, fun other b hb => ?_⟩
    rw [List.lookup_cons] at hb
    split at hb
    · next e => cases hb; rw [LawfulBEq.eq_of_beq e]
    · exact h _ _ hb

/-- What `pushAttribute` gives is right: the text of the attribute is added, and the names stay right. -/
def Adds (target : Chunks) (s : Units) (r : Option (Chunks × List (Units × Bool))) : Prop :=
  ∃ target' names', r = some (target', names') ∧ textOf target' = textOf target ++ s ∧ NamesRight names'

theorem Adds.same {target : Chunks} {names : List (Units × Bool)} {s : Units} (right : NamesRight names) {r : Option Chunks} (h : ∃ t, r = some t ∧ textOf t = textOf target ++ s) :
    Adds target s (r.map (·, names)) := by
  obtain ⟨t, rfl, e⟩ := h
  exact ⟨t, names, rfl, e, right⟩

theorem nothing_added {target : Chunks} : ∃ t, some target = some t ∧ textOf t = textOf target ++ [] := ⟨target, rfl, (List.append_nil _).symm⟩

/-- `"" + value`, when React does that only for a text or a Number. -/
theorem stringOf_is {n : Node} {v : Value} (h : Of n v) {s : Units} (hs : v.text? = some s) : stringOf n = some s := by
  cases h <;> cases hs <;> rfl

theorem text_none {n : Node} {v : Value} (h : Of n v) : v.text? = none ↔ (isNullish n || !isNoCode n || isBoolean n) = true := by
  cases h <;> simp [Value.text?, isNullish, isNoCode, isBoolean]

/-- A URL is written as it is, but for one that would run a script. -/
theorem pushUrl_is (plain : PlainNumbers) {target : Chunks} {name : Units} {n : Node} {v : Value} (h : Of n v) :
    ∃ t, pushUrl target name n = some t ∧ textOf t = textOf target ++ writtenIf name (v.text?.map safeUrl) := by
  unfold pushUrl
  cases hv : v.text? with
  | none => rw [(text_none h).1 hv]; exact nothing_added
  | some s =>
    have no : (isNullish n || !isNoCode n || isBoolean n) = false := by
      rw [← Bool.not_eq_true, ← text_none h, hv]; exact nofun
    rw [no, stringOf_is h hv]
    exact pushWritten_is plain (.text (sanitizeURL s)) rfl

/-- For which names and values something is said (`isPlainAttribute`). -/
theorem plain_style {name : Units} {v : Value} (h : isPlainAttribute name v = true) : (name == ("style" : Units)) = false ∧ name ≠ ("children" : Units) ∧ name ≠ ("dangerouslySetInnerHTML" : Units) := by
  unfold isPlainAttribute at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨beq_eq_false_iff_ne.2 h.1.2, h.1.1.1, h.1.1.2⟩

/-- Where React wants a Number, it gets one, or nothing that it writes. -/
theorem plain_number {name : Units} {v : Value} (h : isPlainAttribute name v = true) (is : isOneOf name (positives ++ numbers) = true) : v.isNumeric = true := by
  unfold isPlainAttribute at h
  rw [is] at h
  exact (Bool.or_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).resolve_left (by decide)

/-- A name that is in a list is one of it. -/
theorem isOneOf_iff {name : Units} {names : List String} : isOneOf name names = true ↔ ∃ n ∈ names, name = (n : Units) := by
  simp [isOneOf, List.any_eq_true]

theorem isOneOf_append {name : Units} {as bs : List String} : isOneOf name (as ++ bs) = (isOneOf name as || isOneOf name bs) := by
  unfold isOneOf; exact List.any_append

theorem Of.empty {n : Node} {v : Value} (h : Of n v) : isEmptyText n = v.isEmpty := by
  cases h with
  | text s => cases s <;> rfl
  | _ => rfl

/-- All other names. -/
theorem pushOther_is (plain : PlainNumbers) {target : Chunks} {names : List (Units × Bool)} (right : NamesRight names) {name : Units} {n : Node} {v : Value} (h : Of n v) (some_ : isNullish n = false) :
    Adds target (if !isSafeName name then [] else if isOneOf ((name.map small).take 5) dataOrAria then writtenIf name v.anyText? else writtenIf name v.text?) (pushOther target names name n) := by
  obtain ⟨safe, right'⟩ := isAttributeNameSafe_is right name
  unfold pushOther
  generalize isAttributeNameSafe names name = r at safe right'
  obtain ⟨b, names'⟩ := r
  simp only at safe right' ⊢
  rw [safe]
  cases isSafeName name with
  | false => exact ⟨target, names', rfl, (List.append_nil _).symm, right'⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    have one {s : Units} (hs : v.anyText? = some s) : Adds target (writtenIf name v.anyText?) ((pushWritten target name n).map (·, names')) := by
      rw [hs]; exact .same right' (pushWritten_is plain h hs)
    cases h with
    | undefined | null => cases some_
    | code => cases isOneOf ((name.map small).take 5) dataOrAria <;> exact ⟨target, names', rfl, (List.append_nil _).symm, right'⟩
    | bool b =>
      cases isOneOf ((name.map small).take 5) dataOrAria with
      | true => exact one rfl
      | false => exact ⟨target, names', rfl, (List.append_nil _).symm, right'⟩
    | text s => cases isOneOf ((name.map small).take 5) dataOrAria <;> exact one rfl
    | number x => cases isOneOf ((name.map small).take 5) dataOrAria <;> exact one rfl

/-- Both ask the same question. -/
theorem Adds.both {target : Chunks} {c : Bool} {s s' : Units} {r r' : Option (Chunks × List (Units × Bool))} (yes : c = true → Adds target s r) (no : c = false → Adds target s' r') :
    Adds target (if c = true then s else s') (if c = true then r else r') := by
  cases c with
  | true => exact yes rfl
  | false => exact no rfl

/-- spec 031 DEC-3: `pushAttribute` writes what `givenText` says. -/
theorem pushAttribute_is (plain : PlainNumbers) {target : Chunks} {names : List (Units × Bool)} (right : NamesRight names) {name : Units} {n : Node} {v : Value} (h : Of n v)
    (some_ : isNullish n = false) (spoken : isPlainAttribute name v = true) : Adds target (givenText name v) (pushAttribute target names name n) := by
  have number (is : isOneOf name (positives ++ numbers) = true) := plain_number spoken is
  unfold pushAttribute givenText
  cases renamed.find? fun a => name == (a.1 : Units) with
  | some a => exact .same right (pushStringAttribute_is plain h some_)
  | none =>
    dsimp only
    rw [(plain_style spoken).1, h.empty]
    refine (?_ : Adds target _ (if false = true then _ else _))
    refine (?_ : Adds target _ _)
    show Adds target _ (if isOneOf name plainNames = true then _ else _)
    -- both ask about the same names in the same order
    refine .both (fun _ => .same right (pushStringAttribute_is plain h some_)) fun _ => ?_
    refine .both (fun _ => .same right nothing_added) fun _ => ?_
    refine .both (fun _ => .same right (pushUrl_is plain h)) fun _ => ?_
    refine .both (fun _ => .same right nothing_added) fun _ => ?_
    refine .both (fun _ => .same right ⟨_, rfl, pushBooleanAttribute_is h⟩) fun _ => ?_
    refine .both (fun _ => .same right (pushUrl_is plain h)) fun _ => ?_
    refine .both (fun _ => ?_) fun _ => ?_
    · cases h with
      | undefined | null => cases some_
      | code => exact .same right nothing_added
      | bool b => exact .same right (pushWritten_is plain (.bool b) rfl)
      | text s => exact .same right (pushWritten_is plain (.text s) rfl)
      | number x => exact .same right (pushWritten_is plain (.number x) rfl)
    refine .both (fun _ => .same right ⟨_, rfl, pushBooleanAttribute_is h⟩) fun _ => ?_
    refine .both (fun _ => ?_) fun _ => ?_
    · cases h with
      | undefined | null => cases some_
      | code => exact .same right nothing_added
      | bool b => cases b with
        | true => exact .same right ⟨_, rfl, text_empty⟩
        | false => exact .same right nothing_added
      | text s => exact .same right (pushWritten_is plain (.text s) rfl)
      | number x => exact .same right (pushWritten_is plain (.number x) rfl)
    refine .both (fun is => ?_) fun _ => ?_
    · have number := number (by rw [isOneOf_append, is]; rfl)
      cases h with
      | undefined | null => cases some_
      | bool | text => cases number
      | code => exact .same right nothing_added
      | number x =>
        show Adds target (if (x == .nan || Binary64.lt x (.ofRat 1)) = true then [] else _) (Option.map _ (if (x == .nan || Binary64.lt x (.ofRat 1)) = true then _ else _))
        cases (x == .nan || Binary64.lt x (.ofRat 1)) with
        | true => exact .same right nothing_added
        | false => exact .same right (pushWritten_is plain (.number x) rfl)
    refine .both (fun is => ?_) fun _ => ?_
    · have number := number (by rw [isOneOf_append, is, Bool.or_true])
      cases h with
      | undefined | null => cases some_
      | bool | text => cases number
      | code => exact .same right nothing_added
      | number x =>
        show Adds target (if (x == .nan) = true then [] else _) (Option.map _ (if (x == .nan) = true then _ else _))
        cases (x == .nan) with
        | true => exact .same right nothing_added
        | false => exact .same right (pushWritten_is plain (.number x) rfl)
    refine .both (fun _ => .same right nothing_added) fun _ => ?_
    exact pushOther_is plain right h some_

/-! ## Tags -/

/-- What React remembers of tags. -/
def StartsRight (starts : List (Units × Units)) : Prop := ∀ tag chunk, starts.lookup tag = some chunk → chunk = ("<" : Units) ++ tag
def EndsRight (ends : List (Units × Units)) : Prop := ∀ tag chunk, ends.lookup tag = some chunk → chunk = ("</" : Units) ++ tag ++ (">" : Units)

/-- The caches say what is so. Empty ones do. -/
structure Caches.Right (c : Caches) : Prop where
  names : NamesRight c.names
  starts : StartsRight c.starts
  ends : EndsRight c.ends

theorem Caches.right_empty : ({} : Caches).Right where
  names _ _ h := nomatch h
  starts _ _ h := nomatch h
  ends _ _ h := nomatch h

theorem startChunkForTag_is {starts : List (Units × Units)} (right : StartsRight starts) {tag : Units} (valid : isValidTag tag = true) :
    ∃ starts', startChunkForTag starts tag = some (("<" : Units) ++ tag, starts') ∧ StartsRight starts' := by
  unfold startChunkForTag
  split
  · next chunk h => exact ⟨starts, by rw [right _ _ h], right⟩
  · rw [valid]
    refine ⟨_, rfl, fun other chunk h => ?_⟩
    rw [List.lookup_cons] at h
    split at h
    · next e => cases h; rw [LawfulBEq.eq_of_beq e]
    · exact right _ _ h

theorem endChunkForTag_is {ends : List (Units × Units)} (right : EndsRight ends) (tag : Units) :
    (endChunkForTag ends tag).1 = ("</" : Units) ++ tag ++ (">" : Units) ∧ EndsRight (endChunkForTag ends tag).2 := by
  unfold endChunkForTag
  split
  · next chunk h => exact ⟨right _ _ h, right⟩
  · refine ⟨rfl, fun other chunk h => ?_⟩
    rw [List.lookup_cons] at h
    split at h
    · next e => cases h; rw [LawfulBEq.eq_of_beq e]
    · exact right _ _ h

/-! ## Properties -/

/-- What is written for the attributes of an element. -/
def attributesText (tag : Units) (vs : List (Units × Value)) : Units := vs.flatMap fun a => attributeOf tag a.1 a.2

/-- An attribute that isn't there, or that is an empty `href` of a link, is written in the loop over the properties. All others are for `pushAttribute`. -/
theorem attributeOf_is {tag name : Units} {n : Node} {v : Value} (h : Of n v) :
    attributeOf tag name v = if isNullish n then [] else if tag == ("a" : Units) && name == ("href" : Units) && isEmptyText n then written name [] else givenText name v := by
  cases h with
  | undefined | null => rfl
  | bool | number | code => simp [isNullish, isEmptyText, attributeOf, attributeText]
  | text s =>
    cases s with
    | nil =>
      simp only [isNullish, isEmptyText, Bool.false_eq_true, ite_false, Bool.and_true]
      rfl
    | cons u us => simp [isNullish, isEmptyText, attributeOf, attributeText]

/-- The content that the loop over the properties ends with: the last `children` that isn't *null* or *undefined*. -/
def lastContent : List (Units × Node) → Node → Node
  | [], children => children
  | (name, n) :: ps, children => if isNullish n then lastContent ps children else if name == ("children" : Units) then lastContent ps n else lastContent ps children

/-- The loop over the properties writes the attributes in their order, and keeps the content. -/
theorem pushProps_is (plain : PlainNumbers) {tag : Units} : ∀ {ps : List (Units × Node)} {vs : List (Units × Value)} {target : Chunks} {names : List (Units × Bool)} {children : Node}, NamesRight names →
    attributesOf ps = some vs → vs.all (fun a => isPlainAttribute a.1 a.2) = true →
    ∃ target' names', pushProps (tag == ("a" : Units)) ps target names children = some (target', names', lastContent ps children) ∧ textOf target' = textOf target ++ attributesText tag vs ∧ NamesRight names'
  | [], _, target, names, children, right, hv, _ => by cases hv; exact ⟨target, names, rfl, (List.append_nil _).symm, right⟩
  | (name, n) :: ps, vs, target, names, children, right, hv, spoken => by
    unfold attributesOf at hv
    unfold pushProps lastContent
    split at hv
    · next e =>
      -- the content
      subst e
      cases hn : isNullish n with
      | true =>
        simp only [ite_true]
        exact pushProps_is plain right hv spoken
      | false =>
        simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
        exact pushProps_is plain right hv spoken
    · next ne =>
      split at hv
      case h_2 => cases hv
      next v vs' hn hps =>
      cases hv
      have h := of_value hn
      rw [List.all_cons, Bool.and_eq_true] at spoken
      have noContent : (name == ("children" : Units)) = false := beq_eq_false_iff_ne.2 ne
      have noHtml : (name == ("dangerouslySetInnerHTML" : Units)) = false := beq_eq_false_iff_ne.2 (plain_style spoken.1).2.2
      have text : attributesText tag ((name, v) :: vs') = attributeOf tag name v ++ attributesText tag vs' := List.flatMap_cons
      rw [text, attributeOf_is h, noContent, noHtml]
      cases hnull : isNullish n with
      | true =>
        simp only [ite_true, Bool.false_eq_true, ite_false, List.nil_append]
        exact pushProps_is plain right hps spoken.2
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases hlink : tag == ("a" : Units) && name == ("href" : Units) && isEmptyText n with
        | true =>
          simp only [ite_true]
          have isHref : name = ("href" : Units) := by simp only [Bool.and_eq_true] at hlink; exact LawfulBEq.eq_of_beq hlink.1.2
          obtain ⟨t, ht, e⟩ := pushStringAttribute_is plain (target := target) (name := ("href" : Units)) (.text []) rfl
          rw [ht]
          obtain ⟨t', names', h', e', right'⟩ := pushProps_is plain (target := t) (children := children) (tag := tag) right hps spoken.2
          refine ⟨t', names', h', ?_, right'⟩
          rw [e', e, isHref, List.append_assoc]; rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          obtain ⟨t, names₁, ht, e, right₁⟩ := pushAttribute_is plain (target := target) right h hnull spoken.1
          rw [ht]
          obtain ⟨t', names', h', e', right'⟩ := pushProps_is plain (target := t) (children := children) (tag := tag) right₁ hps spoken.2
          exact ⟨t', names', h', by rw [e', e, List.append_assoc], right'⟩

/-- An element without an end has no content: the loop over its properties writes them, and finds no `children`. -/
theorem pushClosedProps_is (plain : PlainNumbers) {tag : Units} (noLink : (tag == ("a" : Units)) = false) : ∀ {ps : List (Units × Node)} {vs : List (Units × Value)} {target : Chunks}
    {names : List (Units × Bool)}, NamesRight names → attributesOf ps = some vs → vs.all (fun a => isPlainAttribute a.1 a.2) = true → lastContent ps .null = .null →
    (∀ name n, (name, n) ∈ ps → name = ("children" : Units) → isNullish n = true) →
    ∃ target' names', pushClosedProps ps target names = some (target', names') ∧ textOf target' = textOf target ++ attributesText tag vs ∧ NamesRight names'
  | [], _, target, names, right, hv, _, _, _ => by cases hv; exact ⟨target, names, rfl, (List.append_nil _).symm, right⟩
  | (name, n) :: ps, vs, target, names, right, hv, spoken, last, closed => by
    have closed' : ∀ name n, (name, n) ∈ ps → name = ("children" : Units) → isNullish n = true := fun name n hm => closed name n (List.mem_cons_of_mem _ hm)
    unfold attributesOf at hv
    unfold pushClosedProps
    unfold lastContent at last
    split at hv
    · next e =>
      rw [closed name n List.mem_cons_self e] at last ⊢
      simp only [ite_true] at last ⊢
      exact pushClosedProps_is plain noLink right hv spoken last closed'
    · next ne =>
      split at hv
      case h_2 => cases hv
      next v vs' hn hps =>
      cases hv
      have h := of_value hn
      rw [List.all_cons, Bool.and_eq_true] at spoken
      have noContent : (name == ("children" : Units)) = false := beq_eq_false_iff_ne.2 ne
      have noHtml : (name == ("dangerouslySetInnerHTML" : Units)) = false := beq_eq_false_iff_ne.2 (plain_style spoken.1).2.2
      have text : attributesText tag ((name, v) :: vs') = attributeOf tag name v ++ attributesText tag vs' := List.flatMap_cons
      rw [text, attributeOf_is h, noContent, noHtml, noLink]
      rw [noContent] at last
      cases hnull : isNullish n with
      | true =>
        rw [hnull] at last
        simp only [ite_true, List.nil_append] at last ⊢
        exact pushClosedProps_is plain noLink right hps spoken.2 last closed'
      | false =>
        rw [hnull] at last
        simp only [Bool.false_eq_true, ite_false, Bool.false_and, Bool.or_self] at last ⊢
        obtain ⟨t, names₁, ht, e, right₁⟩ := pushAttribute_is plain (target := target) right h hnull spoken.1
        rw [ht]
        obtain ⟨t', names', h', e', right'⟩ := pushClosedProps_is plain (target := t) (tag := tag) noLink right₁ hps spoken.2 last closed'
        exact ⟨t', names', h', by rw [e', e, List.append_assoc], right'⟩

/-! ## The content of an element -/

/-- No name is there twice. React gets its properties as an object, so that is always so. -/
def NoneTwice (ps : List (Units × Node)) : Prop := (ps.map (·.1)).Nodup

/-- With each name once, the content is the one that `contentOf` finds, but for *null* and *undefined*, which are the same. -/
theorem lastContent_is : ∀ {ps : List (Units × Node)} {t : Tree} {children : Node}, NoneTwice ps → contentOf ps = some t → (∃ n, (("children" : Units), n) ∈ ps) ∨ treeOf children = some t ∧ t = .nothing →
    treeOf (lastContent ps children) = some t ∨ (lastContent ps children = children ∧ t = .nothing)
  | [], t, children, _, hc, _ => by cases hc; exact .inr ⟨rfl, rfl⟩
  | (name, n) :: ps, t, children, once, hc, there => by
    have once' : NoneTwice ps := (List.nodup_cons.1 once).2
    have notAgain : name ∉ ps.map (·.1) := (List.nodup_cons.1 once).1
    unfold contentOf at hc
    unfold lastContent
    split at hc
    · next e =>
      subst e
      -- it isn't there again
      have stays : ∀ (qs : List (Units × Node)) (c : Node), ("children" : Units) ∉ qs.map (·.1) → lastContent qs c = c := by
        intro qs
        induction qs with
        | nil => intro c _; rfl
        | cons q qs ih =>
          intro c hq
          obtain ⟨name, n⟩ := q
          rw [List.map_cons, List.mem_cons, not_or] at hq
          unfold lastContent
          rw [show (name == ("children" : Units)) = false from beq_eq_false_iff_ne.2 fun e => hq.1 e.symm]
          simp only [Bool.false_eq_true, ite_false, ite_self]
          exact ih c hq.2
      cases hn : isNullish n with
      | true =>
        simp only [ite_true]
        rw [stays ps children notAgain]
        refine .inr ⟨rfl, ?_⟩
        cases n <;> first | (cases hn; done) | (unfold treeOf at hc; cases hc; rfl)
      | false =>
        simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
        rw [stays ps n notAgain]
        exact .inl hc
    · next ne =>
      rw [show (name == ("children" : Units)) = false from beq_eq_false_iff_ne.2 ne]
      simp only [Bool.false_eq_true, ite_false, ite_self]
      refine lastContent_is once' hc ?_
      rcases there with ⟨m, hm⟩ | h
      · rcases List.mem_cons.1 hm with e | hm
        · cases e; exact absurd rfl ne
        · exact .inl ⟨m, hm⟩
      · exact .inr h

/-! ## The order of the properties -/

theorem ordered_other {α : Type} {tag : Units} (h : tag ≠ ("button" : Units)) (ps : List (Units × α)) : ordered tag ps = ps := by
  unfold ordered; rw [beq_eq_false_iff_ne.2 h]; rfl

theorem mem_ordered {α : Type} {tag : Units} {ps : List (Units × α)} {p : Units × α} (h : p ∈ ordered tag ps) : p ∈ ps := by
  unfold ordered at h
  split at h
  · rcases List.mem_append.1 h with h | h
    · exact (List.mem_filter.1 h).1
    · obtain ⟨_, _, h⟩ := List.mem_flatMap.1 h; exact (List.mem_filter.1 h).1
  · exact h

theorem attributesOf_append : ∀ {ps qs : List (Units × Node)} {vs ws : List (Units × Value)}, attributesOf ps = some vs → attributesOf qs = some ws → attributesOf (ps ++ qs) = some (vs ++ ws)
  | [], _, _, _, h, h' => by cases h; exact h'
  | (name, n) :: ps, qs, vs, ws, h, h' => by
    unfold attributesOf at h
    rw [List.cons_append]
    unfold attributesOf
    split at h
    · next e => rw [ite_eq_left e]; exact attributesOf_append h h'
    · next ne =>
      rw [ite_eq_right ne]
      split at h
      case h_2 => cases h
      next hn hps => cases h; rw [hn, attributesOf_append hps h']; rfl

theorem attributesOf_filter (q : Units → Bool) : ∀ {ps : List (Units × Node)} {vs : List (Units × Value)}, attributesOf ps = some vs → attributesOf (ps.filter (q ·.1)) = some (vs.filter (q ·.1))
  | [], _, h => by cases h; rfl
  | (name, n) :: ps, vs, h => by
    unfold attributesOf at h
    rw [List.filter_cons]
    split at h
    · next e =>
      split
      · unfold attributesOf; rw [ite_eq_left e]; exact attributesOf_filter q h
      · exact attributesOf_filter q h
    · next ne =>
      split at h
      case h_2 => cases h
      next hn hps =>
      cases h
      rw [List.filter_cons]
      dsimp only
      split
      · unfold attributesOf; rw [ite_eq_right ne, hn, attributesOf_filter q hps]
      · exact attributesOf_filter q hps

theorem attributesOf_ordered (tag : Units) {ps : List (Units × Node)} {vs : List (Units × Value)} (h : attributesOf ps = some vs) : attributesOf (ordered tag ps) = some (ordered tag vs) := by
  unfold ordered
  split
  · refine attributesOf_append (attributesOf_filter (!isOneOf · ofForm) h) ?_
    generalize ofForm = names
    induction names with
    | nil => rfl
    | cons name names ih => rw [List.flatMap_cons, List.flatMap_cons]; exact attributesOf_append (attributesOf_filter (· == (name : Units)) h) ih
  · exact h

theorem lastContent_cons (name : Units) (n : Node) (ps : List (Units × Node)) (children : Node) :
    lastContent ((name, n) :: ps) children = lastContent ps (if !isNullish n && name == ("children" : Units) then n else children) := by
  conv => lhs; unfold lastContent
  cases isNullish n <;> cases name == ("children" : Units) <;> rfl

theorem lastContent_append : ∀ (ps qs : List (Units × Node)) (children : Node), lastContent (ps ++ qs) children = lastContent qs (lastContent ps children)
  | [], _, _ => rfl
  | (name, n) :: ps, qs, children => by rw [List.cons_append, lastContent_cons, lastContent_cons, lastContent_append ps qs]

theorem lastContent_filter {q : Units → Bool} (keeps : q ("children" : Units) = true) :
    ∀ (ps : List (Units × Node)) (children : Node), lastContent (ps.filter (q ·.1)) children = lastContent ps children
  | [], _ => rfl
  | (name, n) :: ps, children => by
    rw [List.filter_cons, lastContent_cons]
    split
    · rw [lastContent_cons, lastContent_filter keeps ps]
    · next no => rw [beq_eq_false_iff_ne.2 fun e => no (by rw [e]; exact keeps), Bool.and_false, lastContent_filter keeps ps]; rfl

theorem lastContent_none : ∀ {ps : List (Units × Node)}, (∀ p ∈ ps, p.1 ≠ ("children" : Units)) → ∀ children : Node, lastContent ps children = children
  | [], _, _ => rfl
  | (name, n) :: ps, h, children => by
    rw [lastContent_cons, beq_eq_false_iff_ne.2 (h _ List.mem_cons_self), Bool.and_false]
    exact lastContent_none (fun p hp => h p (List.mem_cons_of_mem _ hp)) children

theorem lastContent_ordered (tag : Units) (ps : List (Units × Node)) (children : Node) : lastContent (ordered tag ps) children = lastContent ps children := by
  unfold ordered
  split
  · rw [lastContent_append, lastContent_filter (q := (!isOneOf · ofForm)) (by decide)]
    refine lastContent_none (fun p hp e => ?_) _
    obtain ⟨name, hn, h⟩ := List.mem_flatMap.1 hp
    have is := LawfulBEq.eq_of_beq (List.mem_filter.1 h).2
    exact (by decide : ∀ n ∈ ofForm, (n : Units) ≠ ("children" : Units)) name hn (is.symm.trans e)
  · rfl

/-- Something is said of a button that calls no function. -/
theorem not_called {tag : Units} : ∀ {ps : List (Units × Node)} {vs : List (Units × Value)}, attributesOf ps = some vs → vs.all (fun a => !isCalled tag a.1 a.2) = true →
    ps.any (fun p => tag == ("button" : Units) && p.1 == ("formAction" : Units) && !isNoCode p.2) = false
  | [], _, _, _ => rfl
  | (name, n) :: ps, vs, h, no => by
    unfold attributesOf at h
    rw [List.any_cons]
    split at h
    · next e => subst e; rw [not_called h no]; simp [show (("children" : Units) == ("formAction" : Units)) = false from by decide]
    · split at h
      case h_2 => cases h
      next v _ hn hps =>
      cases h
      rw [List.all_cons, Bool.and_eq_true] at no
      have same : isNoCode n = !v.isCode := by cases of_value hn <;> rfl
      have one := no.1
      unfold isCalled at one
      rw [not_called hps no.2, Bool.or_false, same, Bool.not_not]
      exact Bool.not_eq_true' _ ▸ one

/-! ## How deep the calls are -/

mutual
/-- How many calls inside each other `renderNodeDestructive` needs at most for a value. -/
def depth : Node → Nat
  | .array items => depths items + 1
  | .element _ _ props => depthOfContent props + 3
  | _ => 1
/-- The same of the elements of an Array, for `renderChildrenArray`, which goes one call deeper here for each element. In React that is a loop. -/
def depths : List Node → Nat
  | [] => 1
  | n :: ns => max (depth n + 1) (depths ns) + 1
def depthOfContent : List (Units × Node) → Nat
  | [] => 1
  | (_, n) :: ps => max (depth n) (depthOfContent ps)
end

/-! ## The tree -/

/-- What React has, and what it's for `html`: the text so far, and whether it ends with a text. -/
structure Shows (s : State) (before : State) (r : Units × Bool) : Prop where
  text : textOf s.chunks = textOf before.chunks ++ r.1
  last : s.lastPushedText = r.2
  caches : s.caches.Right

theorem pushTextInstance_is {target : Chunks} {t : Units} {embedded : Bool} :
    textOf (pushTextInstance target t embedded).1 = textOf target ++ (textPiece embedded t).1 ∧ (pushTextInstance target t embedded).2 = (textPiece embedded t).2 := by
  unfold pushTextInstance textPiece
  cases t with
  | nil => exact ⟨(List.append_nil _).symm, rfl⟩
  | cons u us =>
    refine ⟨?_, rfl⟩
    cases embedded with
    | true => simp [textOf, List.append_assoc]
    | false => simp [textOf]

/-- What `pushStartInstance` writes of an element that has an end, and what is left to render. -/
theorem pushStartInstance_open (plain : PlainNumbers) {target : Chunks} {c : Caches} (right : c.Right) {tag : Units} {props : List (Units × Node)} {vs : List (Units × Value)} (isPlain : isPlainTag tag = true)
    (isOpen : isOneOf tag voidTags = false) (hv : attributesOf props = some vs) (spoken : vs.all (fun a => isPlainAttribute a.1 a.2) = true) (quiet : vs.all (fun a => !isCalled tag a.1 a.2) = true) :
    ∃ rest target' c', pushStartInstance target c tag props = some (rest, target', c') ∧ c'.Right ∧
      ((∃ s, lastContent props .null = .text s ∧ isOneOf tag ["pre", "listing"] = false ∧ rest = .null ∧
          textOf target' = textOf target ++ (("<" : Units) ++ tag ++ attributesText tag (ordered tag vs) ++ (">" : Units)) ++ escape s) ∨
        (rest = lastContent props .null ∧
          textOf target' = textOf target ++ (("<" : Units) ++ tag ++ attributesText tag (ordered tag vs) ++ (">" : Units)) ++
            (if isOneOf tag ["pre", "listing"] && beginsLine (lastContent props .null) then ("\n" : Units) else []))) := by
  have valid : isValidTag tag = true := by unfold isPlainTag at isPlain; simp only [Bool.and_eq_true] at isPlain; exact isPlain.1.1
  obtain ⟨starts', hs, rightS⟩ := startChunkForTag_is right.starts valid
  obtain ⟨t₁, names', hp, e, rightN⟩ := pushProps_is plain (tag := tag) (target := target ++ [("<" : Units) ++ tag]) (children := .null) right.names (attributesOf_ordered tag hv)
    (List.all_eq_true.2 fun a ha => List.all_eq_true.1 spoken a (mem_ordered ha))
  rw [lastContent_ordered] at hp
  have e' : textOf (t₁ ++ [(">" : Units)]) = textOf target ++ (("<" : Units) ++ tag ++ attributesText tag (ordered tag vs) ++ (">" : Units)) := by
    rw [textOf_append, e, textOf_append]; simp [textOf, List.append_assoc]
  unfold pushStartInstance
  rw [isPlain, not_called hv quiet]
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]
  rw [hs]
  simp only [Option.bind_some]
  rw [isOpen]
  simp only [Bool.false_eq_true, ite_false]
  rw [hp]
  simp only [Option.map_some]
  have right' : ({ c with starts := starts', names := names' } : Caches).Right := ⟨rightN, rightS, right.ends⟩
  cases pre : isOneOf tag ["pre", "listing"] with
  | true =>
    simp only [ite_true, Bool.true_and]
    refine ⟨_, _, _, rfl, right', .inr ⟨rfl, ?_⟩⟩
    cases beginsLine (lastContent props .null) with
    | true => simp only [ite_true]; rw [textOf_append, e']; simp [textOf]
    | false => simp only [Bool.false_eq_true, ite_false]; rw [e', List.append_nil]
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.false_and, List.append_nil]
    generalize lastContent props .null = rest
    cases rest with
    | text s => exact ⟨_, _, _, rfl, right', .inl ⟨s, rfl, trivial, rfl, by rw [textOf_append, e']; simp [textOf]⟩⟩
    | _ => exact ⟨_, _, _, rfl, right', .inr ⟨rfl, e'⟩⟩

theorem void_no_link : ∀ n ∈ voidTags, ((n : Units) == ("a" : Units)) = false := by decide
theorem void_no_button {tag : Units} (h : isOneOf tag voidTags = true) : tag ≠ ("button" : Units) := by
  obtain ⟨n, hn, rfl⟩ := isOneOf_iff.1 h
  exact (by decide : ∀ n ∈ voidTags, (n : Units) ≠ ("button" : Units)) n hn

/-- A void element writes its attributes and no end. -/
theorem pushStartInstance_void (plain : PlainNumbers) {target : Chunks} {c : Caches} (right : c.Right) {tag : Units} {props : List (Units × Node)} {vs : List (Units × Value)} (isPlain : isPlainTag tag = true)
    (isVoid : isOneOf tag voidTags = true) (hv : attributesOf props = some vs) (spoken : vs.all (fun a => isPlainAttribute a.1 a.2) = true) (quiet : vs.all (fun a => !isCalled tag a.1 a.2) = true)
    (last : lastContent props .null = .null)
    (closed : ∀ name n, (name, n) ∈ props → name = ("children" : Units) → isNullish n = true) :
    ∃ target' c', pushStartInstance target c tag props = some (.null, target', c') ∧ c'.Right ∧ textOf target' = textOf target ++ (("<" : Units) ++ tag ++ attributesText tag vs ++ ("/>" : Units)) := by
  have valid : isValidTag tag = true := by unfold isPlainTag at isPlain; simp only [Bool.and_eq_true] at isPlain; exact isPlain.1.1
  have noLink : (tag == ("a" : Units)) = false := by
    obtain ⟨n, hn, rfl⟩ := isOneOf_iff.1 isVoid
    exact void_no_link n hn
  obtain ⟨starts', hs, rightS⟩ := startChunkForTag_is right.starts valid
  obtain ⟨t₁, names', hp, e, rightN⟩ := pushClosedProps_is plain (tag := tag) (target := target ++ [("<" : Units) ++ tag]) noLink right.names hv spoken last closed
  unfold pushStartInstance
  rw [isPlain, not_called hv quiet]
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]
  rw [hs]
  simp only [Option.bind_some]
  rw [isVoid]
  simp only [ite_true]
  rw [hp]
  refine ⟨_, _, rfl, ⟨rightN, rightS, right.ends⟩, ?_⟩
  rw [textOf_append, e, textOf_append]; simp [textOf, List.append_assoc]

/-- A value whose objects have each name once. -/
inductive Sane : Node → Prop where
  | undefined : Sane .undefined
  | null : Sane .null
  | bool (b : Bool) : Sane (.bool b)
  | text (s : Units) : Sane (.text s)
  | number (x : Binary64) : Sane (.number x)
  | code : Sane .code
  | array {items : List Node} (each : ∀ n ∈ items, Sane n) : Sane (.array items)
  | element {type : Kind} {key : Option Units} {props : List (Units × Node)} (once : NoneTwice props) (each : ∀ p ∈ props, Sane p.2) : Sane (.element type key props)

theorem lastContent_mem : ∀ {ps : List (Units × Node)} {children : Node}, lastContent ps children = children ∨ ∃ p ∈ ps, lastContent ps children = p.2
  | [], _ => .inl rfl
  | (name, n) :: ps, children => by
    unfold lastContent
    have later (c : Node) : lastContent ps c = c ∨ ∃ p ∈ (name, n) :: ps, lastContent ps c = p.2 :=
      (lastContent_mem (ps := ps) (children := c)).imp id fun ⟨p, hp, e⟩ => ⟨p, List.mem_cons_of_mem _ hp, e⟩
    split
    · exact later children
    · split
      · rcases later n with e | h
        · exact .inr ⟨(name, n), List.mem_cons_self, e⟩
        · exact .inr h
      · exact later children

theorem depth_mem : ∀ {ps : List (Units × Node)} {p : Units × Node}, p ∈ ps → depth p.2 ≤ depthOfContent ps
  | (_, n) :: ps, p, hp => by
    unfold depthOfContent
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (depth_mem hp) (Nat.le_max_right _ _)

theorem depthOfContent_pos : ∀ ps : List (Units × Node), 1 ≤ depthOfContent ps
  | [] => by unfold depthOfContent; exact Nat.le_refl 1
  | (_, n) :: ps => by unfold depthOfContent; exact Nat.le_trans (depthOfContent_pos ps) (Nat.le_max_right _ _)

theorem depth_last {ps : List (Units × Node)} : depth (lastContent ps .null) ≤ depthOfContent ps := by
  rcases lastContent_mem (ps := ps) (children := .null) with e | ⟨p, hp, e⟩
  · rw [e]; unfold depth; exact depthOfContent_pos ps
  · rw [e]; exact depth_mem hp

theorem sane_last {ps : List (Units × Node)} (each : ∀ p ∈ ps, Sane p.2) : Sane (lastContent ps .null) := by
  rcases lastContent_mem (ps := ps) (children := .null) with e | ⟨p, hp, e⟩
  · rw [e]; exact .null
  · rw [e]; exact each p hp

/-- The content that `contentOf` finds is the one that the loop over the properties keeps, when there is none to begin with. -/
theorem content_is {ps : List (Units × Node)} {t : Tree} (once : NoneTwice ps) (hc : contentOf ps = some t) : treeOf (lastContent ps .null) = some t := by
  have none_ : treeOf .null = some .nothing := by unfold treeOf; rfl
  have same : ∀ {qs : List (Units × Node)} {t : Tree}, NoneTwice qs → contentOf qs = some t → treeOf (lastContent qs .null) = some t ∨ (lastContent qs .null = .null ∧ t = .nothing) := by
    intro qs
    induction qs with
    | nil => intro t _ hc; unfold contentOf at hc; cases hc; exact .inr ⟨rfl, rfl⟩
    | cons q qs ih =>
      intro t once hc
      by_cases there : ∃ n, (("children" : Units), n) ∈ q :: qs
      · exact lastContent_is once hc (.inl there)
      · obtain ⟨name, n⟩ := q
        have ne : name ≠ ("children" : Units) := fun e => there ⟨n, by rw [e]; exact List.mem_cons_self⟩
        unfold contentOf at hc
        rw [ite_eq_right ne] at hc
        unfold lastContent
        rw [show (name == ("children" : Units)) = false from beq_eq_false_iff_ne.2 ne]
        simp only [Bool.false_eq_true, ite_false, ite_self]
        exact ih (List.nodup_cons.1 once).2 hc
  rcases same once hc with h | ⟨e, rfl⟩
  · exact h
  · rw [e]; exact none_

/-! ## The theorem -/

/-- What `render` does is right: it comes to an end, and adds what `html` says to the text. -/
def Renders (f : State → Option State) (r : Bool → Units × Bool) : Prop := ∀ s : State, s.caches.Right → ∃ s', f s = some s' ∧ Shows s' s (r s.lastPushedText)

theorem isDescribed_element {tag : Units} {key : Option Units} {vs : List (Units × Value)} {content : Tree} (h : (Tree.element tag key vs content).isDescribed = true) :
    isPlainTag tag = true ∧ vs.all (fun a => isPlainAttribute a.1 a.2) = true ∧ (isOneOf tag voidTags = true → content = .nothing) ∧ content.isDescribed = true := by
  unfold Tree.isDescribed at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1.1.1.1, List.all_eq_true.2 fun a ha => (Bool.and_eq_true_iff.1 (List.all_eq_true.1 h.1.1.1.2 a ha)).1, fun v => ?_, h.2⟩
  have := h.1.2
  rw [v] at this
  cases content <;> first | rfl | (simp at this)

theorem isDescribed_quiet {tag : Units} {key : Option Units} {vs : List (Units × Value)} {content : Tree} (h : (Tree.element tag key vs content).isDescribed = true) :
    vs.all (fun a => !isCalled tag a.1 a.2) = true := by
  unfold Tree.isDescribed at h
  simp only [Bool.and_eq_true] at h
  exact List.all_eq_true.2 fun a ha => (Bool.and_eq_true_iff.1 (List.all_eq_true.1 h.1.1.1.2 a ha)).2

/-- React begins with nothing where it finds *null*. -/
theorem nullish_of {n : Node} (h : treeOf n = some .nothing) : isNullish n = true := by
  cases n with
  | undefined | null => rfl
  | bool | text | number | code | component | provider => unfold treeOf at h; cases h
  | array items =>
    unfold treeOf at h
    split at h <;> cases h
  | element type key props =>
    cases type <;> unfold treeOf at h <;> split at h <;> cases h

theorem closed_of {ps : List (Units × Node)} (once : NoneTwice ps) (hc : contentOf ps = some .nothing) : ∀ name n, (name, n) ∈ ps → name = ("children" : Units) → isNullish n = true := by
  induction ps with
  | nil => intro _ _ h; cases h
  | cons p ps ih =>
    obtain ⟨name', n'⟩ := p
    intro name n hm e
    subst e
    unfold contentOf at hc
    split at hc
    · next e =>
      rcases List.mem_cons.1 hm with h | h
      · cases h; exact nullish_of hc
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) (by rw [show name' = ("children" : Units) from e] at once; exact (List.nodup_cons.1 once).1)
    · next ne =>
      rcases List.mem_cons.1 hm with h | h
      · cases h; exact absurd rfl ne
      · exact ih (List.nodup_cons.1 once).2 hc _ _ h rfl

theorem last_null {ps : List (Units × Node)} (closed : ∀ name n, (name, n) ∈ ps → name = ("children" : Units) → isNullish n = true) : lastContent ps .null = .null := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨name, n⟩ := p
    have ih := ih fun name n hm => closed name n (List.mem_cons_of_mem _ hm)
    unfold lastContent
    split
    · exact ih
    · next no =>
      split
      · next e => exact absurd (closed name n List.mem_cons_self (LawfulBEq.eq_of_beq e)) no
      · exact ih

/-- `props.children`, when there is such a property. -/
theorem lookup_content : ∀ {ps : List (Units × Node)} {t : Tree}, contentOf ps = some t → treeOf ((ps.lookup ("children" : Units)).getD .undefined) = some t
  | [], t, h => by unfold contentOf at h; cases h; show treeOf .undefined = _; unfold treeOf; rfl
  | (name, n) :: ps, t, h => by
    unfold contentOf at h
    rw [List.lookup_cons]
    split at h
    · next e =>
      rw [show (("children" : Units) == name) = true from beq_iff_eq.2 e.symm]
      exact h
    · next ne =>
      rw [show (("children" : Units) == name) = false from beq_eq_false_iff_ne.2 fun e => ne e.symm]
      exact lookup_content h

theorem lookup_mem : ∀ {ps : List (Units × Node)}, (ps.lookup ("children" : Units)).getD .undefined = .undefined ∨ ∃ p ∈ ps, (ps.lookup ("children" : Units)).getD .undefined = p.2
  | [] => .inl rfl
  | (name, n) :: ps => by
    rw [List.lookup_cons]
    split
    · exact .inr ⟨(name, n), List.mem_cons_self, rfl⟩
    · exact (lookup_mem (ps := ps)).imp id fun ⟨p, hp, e⟩ => ⟨p, List.mem_cons_of_mem _ hp, e⟩

theorem line_is {n : Node} {t : Tree} (h : treeOf n = some t) : beginsLine n = beginsWithLine t := by
  cases n with
  | undefined | null => unfold treeOf at h; cases h; rfl
  | bool | number => unfold treeOf at h; cases h; rfl
  | code | component | provider => unfold treeOf at h; cases h
  | text s =>
    unfold treeOf at h; cases h
    cases s with
    | nil => rfl
    | cons u us =>
      unfold beginsLine beginsWithLine
      split
      · next e => cases e; rfl
      · next no => exact (beq_eq_false_iff_ne.2 fun e => no us (by rw [e])).symm
  | array items =>
    unfold treeOf at h
    split at h <;> cases h; rfl
  | element type key props => cases type <;> unfold treeOf at h <;> split at h <;> cases h <;> rfl

/-- spec 031 DEC-3, FR11: with enough room for its calls, React adds to the text what `html` says, for every value that is a described tree. -/
theorem renders (plain : PlainNumbers) : ∀ room : Nat,
    (∀ {n : Node} {t : Tree}, Sane n → treeOf n = some t → t.isDescribed = true → depth n ≤ room → Renders (renderNodeDestructive room · n) fun after => piece after t) ∧
    (∀ {n : Node} {t : Tree}, Sane n → treeOf n = some t → t.isDescribed = true → depth n + 1 ≤ room → Renders (renderNode room · n) fun after => piece after t) ∧
    (∀ {ns : List Node} {ts : List Tree}, (∀ n ∈ ns, Sane n) → treesOf ns = some ts → areDescribed ts = true → depths ns ≤ room → Renders (renderChildrenArray room · ns) fun after => pieces after ts) ∧
    (∀ {type : Kind} {key : Option Units} {props : List (Units × Node)} {t : Tree}, Sane (.element type key props) → treeOf (.element type key props) = some t → t.isDescribed = true →
      depthOfContent props + 2 ≤ room → Renders (renderElement room · type props) fun after => piece after t) := by
  intro room
  induction room with
  | zero =>
    refine ⟨fun {n _} _ _ _ hd => ?_, fun _ _ _ hd => absurd hd (by omega), fun {ns _} _ _ _ hd => ?_, fun _ _ _ hd => absurd hd (by omega)⟩
    · cases n <;> simp [depth] at hd
    · cases ns <;> simp [depths] at hd
  | succ room ih =>
    obtain ⟨destructive, node, array, element⟩ := ih
    refine ⟨fun {n t} sane ht spoken hd => ?_, fun {n t} sane ht spoken hd => ?_, fun {ns ts} sane ht spoken hd => ?_, fun {type key props t} sane ht spoken hd => ?_⟩
    · -- a value
      intro s right
      have texts (u : Units) (r : Units × Bool) (hr : textPiece s.lastPushedText u = r) : ∃ s', (some { s with chunks := (pushTextInstance s.chunks u s.lastPushedText).1, lastPushedText := (pushTextInstance s.chunks u s.lastPushedText).2 }) = some s' ∧ Shows s' s r := by
        obtain ⟨a, b⟩ := pushTextInstance_is (target := s.chunks) (t := u) (embedded := s.lastPushedText)
        exact ⟨_, rfl, by rw [a, hr], by rw [b, hr], right⟩
      cases n with
      | undefined | null | bool =>
        unfold treeOf at ht; cases ht
        exact ⟨s, by unfold renderNodeDestructive; rfl, by unfold piece; exact (List.append_nil _).symm, by unfold piece; rfl, right⟩
      | code | component | provider => unfold treeOf at ht; cases ht
      | text u =>
        unfold treeOf at ht; cases ht
        obtain ⟨s', h, shows⟩ := texts u _ rfl
        exact ⟨s', by unfold renderNodeDestructive; exact h, by unfold piece; exact shows⟩
      | number x =>
        unfold treeOf at ht; cases ht
        obtain ⟨s', h, shows⟩ := texts (numberText x) _ rfl
        exact ⟨s', by unfold renderNodeDestructive; exact h, by unfold piece; exact shows⟩
      | array items =>
        unfold treeOf at ht
        split at ht
        case h_2 => cases ht
        next ts hts =>
        cases ht
        unfold Tree.isDescribed at spoken
        unfold depth at hd
        have each : ∀ n ∈ items, Sane n := by cases sane with | array each => exact each
        obtain ⟨s', h, shows⟩ := array each hts spoken (by omega) s right
        exact ⟨s', by unfold renderNodeDestructive; exact h, by unfold piece; exact shows⟩
      | element type key props =>
        unfold depth at hd
        obtain ⟨s', h, shows⟩ := element sane ht spoken (by omega) s right
        exact ⟨s', by unfold renderNodeDestructive; exact h, shows⟩
    · -- `renderNode`
      intro s right
      obtain ⟨s', h, shows⟩ := destructive sane ht spoken (by omega) s right
      exact ⟨s', by unfold renderNode; exact h, shows⟩
    · -- the elements of an Array, one after the other
      intro s right
      cases ns with
      | nil =>
        unfold treesOf at ht; cases ht
        exact ⟨s, by unfold renderChildrenArray; rfl, by unfold pieces; exact (List.append_nil _).symm, by unfold pieces; rfl, right⟩
      | cons n ns =>
        unfold treesOf at ht
        split at ht
        case h_2 => cases ht
        next t ts' h₁ h₂ =>
        cases ht
        unfold areDescribed at spoken
        rw [Bool.and_eq_true] at spoken
        unfold depths at hd
        obtain ⟨s₁, e₁, shows₁⟩ := node (sane n List.mem_cons_self) h₁ spoken.1 (by omega) s right
        obtain ⟨s₂, e₂, shows₂⟩ := array (fun m hm => sane m (List.mem_cons_of_mem _ hm)) h₂ spoken.2 (by omega) s₁ shows₁.caches
        refine ⟨s₂, ?_, ?_⟩
        · unfold renderChildrenArray
          show (renderNode room s n).bind _ = _
          rw [show renderNode room s n = some s₁ from e₁]; exact e₂
        · rw [shows₁.last] at shows₂
          unfold pieces
          exact ⟨by rw [shows₂.text, shows₁.text, List.append_assoc], shows₂.last, shows₂.caches⟩
    · -- an element
      have once : NoneTwice props := by cases sane with | element once _ => exact once
      have each : ∀ p ∈ props, Sane p.2 := by cases sane with | element _ each => exact each
      intro s right
      cases type with
      | fragment =>
        unfold treeOf at ht
        split at ht
        case h_2 => cases ht
        next t hc =>
        cases ht
        unfold Tree.isDescribed at spoken
        have inside : Sane ((props.lookup ("children" : Units)).getD .undefined) ∧ depth ((props.lookup ("children" : Units)).getD .undefined) ≤ depthOfContent props := by
          rcases lookup_mem (ps := props) with e | ⟨p, hp, e⟩
          · rw [e]; exact ⟨.undefined, by unfold depth; exact depthOfContent_pos props⟩
          · rw [e]; exact ⟨each p hp, depth_mem hp⟩
        obtain ⟨s', h, shows⟩ := destructive inside.1 (lookup_content hc) spoken (Nat.le_trans inside.2 (by omega)) s right
        exact ⟨s', by unfold renderElement; exact h, by unfold piece; exact shows⟩
      | tag tag =>
        unfold treeOf at ht
        split at ht
        case h_2 => cases ht
        next vs content hv hc =>
        cases ht
        obtain ⟨isPlain, attributes, void, inner⟩ := isDescribed_element spoken
        have hl := content_is once hc
        have sane' := sane_last (ps := props) each
        have deep := depth_last (ps := props)
        cases isVoid : isOneOf tag voidTags with
        | true =>
          obtain rfl := void isVoid
          have closed := closed_of once hc
          obtain ⟨target', c', hp, right', text⟩ := pushStartInstance_void plain (target := s.chunks) right isPlain isVoid hv attributes (isDescribed_quiet spoken) (last_null closed) closed
          obtain ⟨s₁, e₁, shows₁⟩ := node (n := .null) (t := .nothing) .null (by unfold treeOf; rfl) (by unfold Tree.isDescribed; rfl) (by unfold depth; have := depthOfContent_pos props; omega)
            { chunks := target', caches := c', lastPushedText := false } right'
          refine ⟨{ s₁ with lastPushedText := false }, ?_, ?_⟩
          · unfold renderElement
            dsimp only at e₁ ⊢
            rw [hp]
            dsimp only [Option.bind_some]
            rw [e₁, isVoid]; rfl
          · have text₁ : textOf s₁.chunks = textOf target' := by rw [shows₁.text]; unfold piece; exact List.append_nil _
            unfold piece
            rw [isVoid, ordered_other (void_no_button isVoid)]
            exact ⟨by rw [text₁, text]; simp [attributesText, List.append_assoc], rfl, shows₁.caches⟩
        | false =>
          obtain ⟨rest, target', c', hp, right', cases_⟩ := pushStartInstance_open plain (target := s.chunks) right isPlain isVoid hv attributes (isDescribed_quiet spoken)
          -- what is rendered inside, and what stands there then
          have inside : ∃ s₁, renderNode room { chunks := target', caches := c', lastPushedText := false } rest = some s₁ ∧ s₁.caches.Right ∧
              textOf s₁.chunks = textOf s.chunks ++ (("<" : Units) ++ tag ++ attributesText tag (ordered tag vs) ++ (">" : Units)) ++
                (if isOneOf tag ["pre", "listing"] && beginsWithLine content then ("\n" : Units) else []) ++ (piece false content).1 := by
            rcases cases_ with ⟨u, e, noPre, rfl, text⟩ | ⟨rfl, text⟩
            · obtain ⟨s₁, e₁, shows₁⟩ := node (n := .null) (t := .nothing) .null (by unfold treeOf; rfl) (by unfold Tree.isDescribed; rfl) (by unfold depth; have := depthOfContent_pos props; omega)
                { chunks := target', caches := c', lastPushedText := false } right'
              refine ⟨s₁, e₁, shows₁.caches, ?_⟩
              have hl := hl
              rw [e] at hl
              unfold treeOf at hl
              cases hl
              have text₁ : textOf s₁.chunks = textOf target' := by rw [shows₁.text]; unfold piece; exact List.append_nil _
              rw [text₁, text, noPre]
              unfold piece textPiece
              cases u with
              | nil => simp [escape, Facts.escapeUnits]
              | cons => simp
            · obtain ⟨s₁, e₁, shows₁⟩ := node sane' hl inner (by omega) { chunks := target', caches := c', lastPushedText := false } right'
              refine ⟨s₁, e₁, shows₁.caches, ?_⟩
              rw [shows₁.text]
              show textOf target' ++ _ = _
              rw [text, line_is hl]
          obtain ⟨s₁, e₁, rightC, text₁⟩ := inside
          obtain ⟨endIs, rightE⟩ := endChunkForTag_is rightC.ends tag
          refine ⟨{ chunks := s₁.chunks ++ [(endChunkForTag s₁.caches.ends tag).1], lastPushedText := false, caches := { s₁.caches with ends := (endChunkForTag s₁.caches.ends tag).2 } }, ?_, ?_⟩
          · unfold renderElement
            dsimp only
            rw [hp]
            dsimp only [Option.bind_some]
            rw [e₁, isVoid]; rfl
          · unfold piece
            rw [isVoid]
            refine ⟨?_, rfl, ⟨rightC.names, rightC.starts, rightE⟩⟩
            show textOf (s₁.chunks ++ [_]) = _
            rw [textOf_append, text₁, endIs]
            simp [textOf, attributesText, List.append_assoc]

/-- A text of a Number has digits, signs, a point and a few letters, and nothing that React escapes. -/
theorem plainNumbers : PlainNumbers := fun x =>
  Facts.escapeUnits_plain fun u hu => (by decide : ∀ u ∈ Facts.numberCharacters, Facts.isEscaped u = false) u (Facts.numberUnits_characters (M := EcmaEngine.model .v8) x u hu)

/-- spec 031 FR8, the half without JavaScript: what React DOM's functions write for a value is `html` of the tree that it is. It may be any tree of described elements, whatever React remembers from before,
when there is room for so many calls inside each other. What React remembers then is right, too. -/
theorem renderToString_html {n : Node} {t : Tree} (sane : Sane n) (is : treeOf n = some t) (spoken : t.isDescribed = true) {room : Nat} (deep : depth n ≤ room) {c : Caches} (right : c.Right) :
    ∃ c', renderToString room c n = some (html t, c') ∧ c'.Right := by
  obtain ⟨s, h, shows⟩ := (renders plainNumbers room).1 sane is spoken deep { chunks := [], lastPushedText := false, caches := c } right
  refine ⟨s.caches, ?_, shows.caches⟩
  have text : textOf s.chunks = html t := shows.text
  have work : performWork room { pendingRootTasks := 1, allPendingTasks := 1 } c n =
      some ({ pendingRootTasks := 0, allPendingTasks := 0, completedRootSegment := some { status := 1, chunks := s.chunks, lastPushedText := s.lastPushedText }, completedPreambleSegments := some [] }, s.caches) := by
    unfold performWork
    dsimp only at h ⊢
    rw [h]
    simp [finishedTask, pushSegmentFinale]
  unfold renderToString
  rw [work, ← text]
  simp [flushCompletedQueues, flushSubtree, writeBootstrap]

/-- So it is for the first page that a server renders. -/
theorem renderToString_first {n : Node} {t : Tree} (sane : Sane n) (is : treeOf n = some t) (spoken : t.isDescribed = true) :
    ∃ c, renderToString (depth n) {} n = some (html t, c) :=
  let ⟨c, h, _⟩ := renderToString_html sane is spoken (Nat.le_refl _) Caches.right_empty
  ⟨c, h⟩

end ReactDom.Server
