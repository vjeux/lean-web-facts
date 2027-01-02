import ReactDom.Parse
import ReactDom.Renders
import ReactDom.Right

/-!
# The parser makes the nodes of a tree of what a server writes for it

`theorem parse_html`: what `html` writes for a tree, read by the parser, is the nodes that `nodes` says, with a comment between two texts. This is about the descriptions alone.
-/

namespace ReactDom.Page

open EcmaEngine

mutual
/-- A node without its attributes, and without those of all inside. -/
def Node.outline : Node → Node
  | .text s => .text s
  | .element tag _ children => .element tag [] (outlineOf children)
def outlineOf : List Node → List Node
  | [] => []
  | n :: ns => n.outline :: outlineOf ns
end

theorem outlineOf_append (ns ms : List Node) : outlineOf (ns ++ ms) = outlineOf ns ++ outlineOf ms := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [List.cons_append, outlineOf, ih]

namespace Parser

/-! ## Pieces of a text -/

theorem run_cons {s : State} {u : Nat} (h : u ≠ 0x0D) (us : Units) : run s (u :: us) = (step s u).bind (run · us) := by
  rw [run.eq_4]
  · exact fun _ e _ => h e
  · exact h

/-- The parser goes with this piece of a text from one state to another one. -/
def Reads (s : State) (piece : Units) (s' : State) : Prop := ∀ us, run s (piece ++ us) = run s' us

theorem Reads.refl (s : State) : Reads s [] s := fun _ => rfl

theorem Reads.trans {s s' s'' : State} {a b : Units} (h : Reads s a s') (h' : Reads s' b s'') : Reads s (a ++ b) s'' := fun us => by rw [List.append_assoc, h, h']

theorem Reads.cons {s s' s'' : State} {u : Nat} {a : Units} (h : u ≠ 0x0D) (e : step s u = some s') (h' : Reads s' a s'') : Reads s (u :: a) s'' := fun us => by
  rw [List.cons_append, run_cons h, e]; exact h' us

theorem Reads.unit {s s' : State} {u : Nat} (h : u ≠ 0x0D) (e : step s u = some s') : Reads s [u] s' := .cons h e (.refl _)

/-! ## Texts -/

/-- The parser in the middle of a text, with these elements open. -/
def inside (o : Open) (os : List Open) : State := { stack := o :: os }

/-- A reference in a text, or in a value. -/
theorem reads_reference {s s' : State} {name : String} {c : Nat} (h : (name, c) ∈ references) (here : s.reference = some []) (e : ({ s with reference := none } : State).add c = some s') :
    Reads s ((name : Units) ++ (";" : Units)) s' := by
  simp only [references, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  obtain ⟨at_, reference, stack⟩ := s
  cases here
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro us <;> exact (congrArg (Option.bind · (run · us)) e)

theorem isEscaped_cases {u : Nat} (h : Facts.isEscaped u = true) : ∃ name, (name, u) ∈ references ∧ Facts.escapeUnit u = 0x26 :: ((name : Units) ++ (";" : Units)) := by
  simp only [Facts.isEscaped, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((rfl | rfl) | rfl) | rfl) | rfl
  · exact ⟨"quot", by decide, rfl⟩
  · exact ⟨"amp", by decide, rfl⟩
  · exact ⟨"#x27", by decide, rfl⟩
  · exact ⟨"lt", by decide, rfl⟩
  · exact ⟨"gt", by decide, rfl⟩

theorem add_data {o : Open} {os : List Open} {u : Nat} (kept : u ≠ 0) (fits : holds o.tag u = true) : (inside o os).add u = some (inside { o with children := addUnit u o.children } os) := by
  simp [inside, State.add, fits, kept]

/-- React writes something else in the place of five characters, and the parser puts each of them back. -/
theorem reads_unit {o : Open} {os : List Open} {u : Nat} (kept : u ≠ 0 ∧ u ≠ 0x0D) (fits : holds o.tag u = true) :
    Reads (inside o os) (Facts.escapeUnit u) (inside { o with children := addUnit u o.children } os) := by
  cases h : Facts.isEscaped u with
  | true =>
    obtain ⟨name, mem, e⟩ := isEscaped_cases h
    rw [e]
    exact .cons (by decide) rfl (reads_reference mem rfl (add_data kept.1 fits))
  | false =>
    rw [Facts.escapeUnit_plain h]
    simp only [Facts.isEscaped, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    refine .unit kept.2 ?_
    have : step (inside o os) u = (inside o os).add u := by simp [step, inside, h]
    rw [this, add_data kept.1 fits]

theorem reads_more {o : Open} {os : List Open} {c : List Item} : ∀ (s w : Units), (∀ u ∈ s, (u ≠ 0 ∧ u ≠ 0x0D) ∧ holds o.tag u = true) →
    Reads (inside { o with children := .text w :: c } os) (escape s) (inside { o with children := .text (w ++ s) :: c } os)
  | [], w, _ => by rw [List.append_nil]; exact .refl _
  | u :: s, w, h => by
    have := (reads_unit (o := { o with children := .text w :: c }) (os := os) (h u List.mem_cons_self).1 (h u List.mem_cons_self).2).trans
      (reads_more (o := o) (os := os) (c := c) s (w ++ [u]) fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [List.append_assoc] at this; exact this

/-- No text is last. So the next one is a node of its own. -/
def NoText (c : List Item) : Prop := ∀ s is, c ≠ .text s :: is

/-- A text. -/
theorem reads_text {o : Open} {os : List Open} {s : Units} (some_ : s ≠ []) (new : NoText o.children) (h : ∀ u ∈ s, (u ≠ 0 ∧ u ≠ 0x0D) ∧ holds o.tag u = true) :
    Reads (inside o os) (escape s) (inside { o with children := .text s :: o.children } os) := by
  cases s with
  | nil => exact absurd rfl some_
  | cons u s =>
    have first := reads_unit (o := o) (os := os) (h u List.mem_cons_self).1 (h u List.mem_cons_self).2
    have : addUnit u o.children = .text [u] :: o.children := by
      unfold addUnit
      split
      · next e => exact absurd e (new _ _)
      · rfl
    rw [this] at first
    exact first.trans (reads_more s [u] fun v hv => h v (List.mem_cons_of_mem _ hv))

/-- The comment between two texts. -/
theorem reads_comment {o : Open} {os : List Open} : Reads (inside o os) "<!-- -->" (inside { o with children := .comment :: o.children } os) := fun _ => rfl

/-! ## Attributes -/

/-- The parser in a start tag, behind its name or behind an attribute. -/
def tagged (o : Open) (os : List Open) : State := { at_ := .beforeName o, stack := os }

theorem reads_value {o : Open} {os : List Open} {name : Units} : ∀ (s w : Units), (∀ u ∈ s, u ≠ 0 ∧ u ≠ 0x0D) →
    Reads { at_ := .value o name w, stack := os } (escape s) { at_ := .value o name (w ++ s), stack := os }
  | [], w, _ => by rw [List.append_nil]; exact .refl _
  | u :: s, w, h => by
    have rest := reads_value (o := o) (os := os) (name := name) s (w ++ [u]) fun v hv => h v (List.mem_cons_of_mem _ hv)
    rw [List.append_assoc] at rest
    refine Reads.trans (b := escape s) ?_ rest
    have kept := h u List.mem_cons_self
    have added (r : Option Units) : ({ at_ := .value o name w, reference := r, stack := os } : State).add u = some { at_ := .value o name (w ++ [u]), reference := r, stack := os } := by
      simp [State.add, kept.1]
    cases e : Facts.isEscaped u with
    | true =>
      obtain ⟨name, mem, e⟩ := isEscaped_cases e
      rw [e]
      exact .cons (by decide) rfl (reads_reference mem rfl (added none))
    | false =>
      rw [Facts.escapeUnit_plain e]
      simp only [Facts.isEscaped, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at e
      refine .unit kept.2 ?_
      have : step { at_ := .value o name w, stack := os } u = ({ at_ := .value o name w, stack := os } : State).add u := by simp [step, e]
      rw [this, added]

/-- What goes on a name has no meaning for the parser. -/
theorem continues_plain {u : Nat} (h : continuesName u = true) : u ≠ 0x0D ∧ u ≠ 0x20 ∧ u ≠ 0x2F ∧ u ≠ 0x3E ∧ u ≠ 0x3D := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd h (by decide)

theorem reads_name {o : Open} {os : List Open} : ∀ (name w : Units), name.all continuesName = true →
    Reads { at_ := .name o w, stack := os } name { at_ := .name o (w ++ name.map small), stack := os }
  | [], w, _ => by rw [List.map_nil, List.append_nil]; exact .refl _
  | u :: name, w, h => by
    obtain ⟨hu, h⟩ := Bool.and_eq_true_iff.1 h
    have rest := reads_name (o := o) (os := os) name (w ++ [small u]) h
    rw [List.append_assoc] at rest
    have p := continues_plain hu
    exact .cons p.1 (by simp [step, p, hu]) rest

/-- An attribute. -/
theorem reads_attribute {o : Open} {os : List Open} {name s : Units} (safe : isSafeName name = true) (kept : ∀ u ∈ s, u ≠ 0 ∧ u ≠ 0x0D) :
    Reads (tagged o os) (written name s) (tagged (o.with (name.map small) s) os) := by
  cases name with
  | nil => cases safe
  | cons u name =>
    obtain ⟨hu, h⟩ := Bool.and_eq_true_iff.1 safe
    have hu : continuesName u = true := by simp [continuesName, hu]
    have p := continues_plain hu
    have first : Reads (tagged o os) (" " : Units) (tagged o os) := .unit (by decide) rfl
    have second : Reads (tagged o os) (u :: name) { at_ := .name o ((u :: name).map small), stack := os } :=
      .cons p.1 (by simp [step, tagged, p, hu]) (reads_name name [small u] h)
    have third : Reads { at_ := .name o ((u :: name).map small), stack := os } ("=\"" : Units) { at_ := .value o ((u :: name).map small) [], stack := os } := fun _ => rfl
    have fourth := reads_value (o := o) (os := os) (name := (u :: name).map small) s [] kept
    have last : Reads { at_ := .value o ((u :: name).map small) ([] ++ s), stack := os } ("\"" : Units) (tagged (o.with ((u :: name).map small) s) os) := .unit (by decide) rfl
    exact (((first.trans second).trans third).trans fourth).trans last

/-! ## What a server writes for a property -/

theorem isKept_iff {s : Units} : isKept s = true ↔ ∀ u ∈ s, u ≠ 0 ∧ u ≠ 0x0D := by simp [isKept, List.all_eq_true]

theorem isKept_url {s : Units} (h : isKept s = true) : isKept (safeUrl s) = true := by unfold safeUrl; split <;> first | decide | exact h

/-- What is written for a way that React has for a property in a browser, and what it's allowed to be. -/
structure Writes (tag : Units) (value : Value) (written_ : Units) (w : Way) : Prop where
  is : written_ = writtenIf w.name (w.text tag value)
  safe : isSafeName w.name = true
  kept : isKept (value.anyText?.getD []) = true → ∀ s, w.text tag value = some s → isKept s = true

theorem isOneOf_sub {name : Units} {as bs : List String} (sub : ∀ a ∈ as, a ∈ bs) (h : isOneOf name bs = false) : isOneOf name as = false := by
  rw [← Bool.not_eq_true, Server.isOneOf_iff] at h ⊢
  exact fun ⟨n, hn, e⟩ => h ⟨n, sub n hn, e⟩

theorem safe_of {name : Units} {names : List String} (all : ∀ n ∈ names, isSafeName (n : Units) = true) (h : isOneOf name names = true) : isSafeName name = true := by
  obtain ⟨n, hn, rfl⟩ := Server.isOneOf_iff.1 h; exact all n hn

theorem flag_written (name : Units) (value : Value) : flagText name value = writtenIf name (flagIf value) := by unfold flagText flagIf; split <;> rfl

/-- The values of a text. -/
theorem kept_text {value : Value} (h : isKept (value.anyText?.getD []) = true) : ∀ s, value.text? = some s → isKept s = true := by
  intro s e; cases value <;> cases e <;> exact h

theorem kept_any {value : Value} (h : isKept (value.anyText?.getD []) = true) : ∀ s, value.anyText? = some s → isKept s = true := by
  intro s e; rw [e] at h; exact h

theorem kept_address {value : Value} (h : isKept (value.anyText?.getD []) = true) : ∀ s, value.text?.map safeUrl = some s → isKept s = true := by
  intro s e
  cases hv : value.text? with
  | none => rw [hv] at e; cases e
  | some url => rw [hv] at e; cases e; exact isKept_url (kept_text h url hv)

theorem kept_flag {value : Value} : ∀ s, flagIf value = some s → isKept s = true := by
  intro s e; unfold flagIf at e; split at e <;> cases e; rfl

/-- What goes for all names but the special ones. -/
theorem attributeOf_plain {tag name : Units} {value : Value} (h : name ≠ ("href" : Units)) (some_ : value ≠ .nothing) : attributeOf tag name value = givenText name value := by
  have link : (name == ("href" : Units)) = false := by simpa using h
  unfold attributeOf
  split
  · rw [link, Bool.and_false]; rfl
  · unfold attributeText; split
    · exact absurd rfl some_
    · rfl

theorem find_none {name : Units} (h : renamed.find? (fun a => name == (a.1 : Units)) = none) : ∀ a ∈ renamed, (name == (a.1 : Units)) = false := by
  intro a ha; simpa using List.find?_eq_none.1 h a ha

/-- The names that only get another one. -/
theorem renamed_way : ∀ a ∈ renamed, ∃ space, wayOf (a.1 : Units) = some { space, name := a.2, text := fun _ v => v.text? } ∧ isSafeName (a.2 : Units) = true := by
  intro a ha
  simp only [renamed, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by decide⟩

/-- spec 031 FR7: a server writes for a property the attribute that React sets in a browser, with the same name and the same text. Only a few names are for a server alone. -/
theorem attributeOf_way {tag name : Units} {value : Value} (plain : isPlainAttribute name value = true) (some_ : value ≠ .nothing) :
    match wayOf name with
    | some w => Writes tag value (attributeOf tag name value) w
    | none => isOneOf name onlyWritten = false → attributeOf tag name value = [] := by
  have number (is : isOneOf name (positives ++ numbers) = true) := Server.plain_number plain is
  by_cases link : name = ("href" : Units)
  · subst link
    show Writes tag value _ { name := "href", text := addressText "href" }
    refine ⟨?_, by decide, fun h s e => ?_⟩
    · cases value with
      | nothing => exact absurd rfl some_
      | text s => cases s with
        | nil => show (if (tag == ("a" : Units) && true) = true then _ else _) = writtenIf _ (if (true && !(tag == ("a" : Units) && true)) = true then none else _)
                 cases tag == ("a" : Units) <;> rfl
        | cons u s => rfl
      | _ => rfl
    · have e : (if _ then none else value.text?.map safeUrl) = some s := e
      split at e
      · cases e
      · exact kept_address h s e
  rw [attributeOf_plain link some_]
  unfold givenText
  cases h : renamed.find? fun a => name == (a.1 : Units) with
  | some a =>
    obtain rfl : name = (a.1 : Units) := LawfulBEq.eq_of_beq (List.find?_some (p := fun a : String × String => name == (a.1 : Units)) h)
    obtain ⟨space, e, safe⟩ := renamed_way a (List.mem_of_find?_eq_some h)
    rw [e]; exact ⟨rfl, safe, kept_text⟩
  | none =>
    have other := find_none h
    have c : (name == ("className" : Units)) = false := other ("className", "class") (by decide)
    have i : (name == ("tabIndex" : Units)) = false := other ("tabIndex", "tabindex") (by decide)
    have spaces : withSpace.find? (fun (n, _) => name == (n : Units)) = none := List.find?_eq_none.2 fun b hb => by
      obtain ⟨a, ha, e⟩ := (by decide : ∀ b ∈ withSpace, ∃ a ∈ renamed, a.1 = b.1) b hb
      have := other a ha; rw [e] at this; simpa using this
    unfold wayOf
    simp only [c, i, spaces, Bool.false_eq_true, ite_false]
    cases p : isOneOf name plainNames with
    | true => exact ⟨rfl, safe_of (by decide) p, kept_text⟩
    | false =>
    cases d : name == ("data" : Units) with
    | true => obtain rfl := LawfulBEq.eq_of_beq d; exact ⟨rfl, by decide, kept_text⟩
    | false =>
    simp only [Bool.or_self, Bool.false_eq_true, ite_false]
    cases s : isOneOf name sources with
    | true =>
      have u : isOneOf name urls = true := by
        obtain ⟨n, hn, rfl⟩ := Server.isOneOf_iff.1 s; exact (by decide : ∀ n ∈ sources, isOneOf (n : Units) urls = true) n hn
      have a : (tag == ("a" : Units) && name == ("href" : Units)) = false := by rw [show (name == ("href" : Units)) = false by simpa using link, Bool.and_false]
      refine ⟨?_, safe_of (by decide) s, fun h s e => ?_⟩
      · show _ = writtenIf name (if (value.isEmpty && !(tag == ("a" : Units) && name == ("href" : Units))) = true then none else _)
        rw [a, u]; cases value.isEmpty <;> rfl
      · have e : (if _ then none else value.text?.map safeUrl) = some s := e
        split at e
        · cases e
        · exact kept_address h s e
    | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    cases u : isOneOf name urls with
    | true => exact ⟨rfl, safe_of (by decide) u, kept_address⟩
    | false =>
    cases n : isOneOf name unwritten with
    | true => simp
    | false =>
    cases o : isOneOf name ["multiple", "muted", "autoFocus", "innerText", "textContent"] with
    | true => simp [onlyWritten, o]
    | false =>
    have f := isOneOf_sub (as := smallFlags) (by decide) o
    simp only [f, Bool.or_self, Bool.false_eq_true, ite_false]
    cases x : name == ("xlinkHref" : Units) with
    | true => exact ⟨rfl, by decide, kept_address⟩
    | false =>
    cases b : isOneOf name withBooleans with
    | true => exact ⟨rfl, safe_of (by decide) b, kept_any⟩
    | false =>
    cases g : isOneOf name flags with
    | true => exact ⟨flag_written name value, safe_of (by decide) g, fun _ => kept_flag⟩
    | false =>
    cases t : isOneOf name flagsOrTexts with
    | true =>
      refine ⟨?_, safe_of (by decide) t, fun h s e => ?_⟩
      · cases value <;> first | rfl | exact flag_written ..
      · cases value <;> first | exact kept_flag s e | exact kept_text h s e
    | false =>
    cases q : isOneOf name positives with
    | true =>
      have := number (by rw [Server.isOneOf_append, q]; rfl)
      refine ⟨?_, safe_of (by decide) q, fun h s e => ?_⟩
      · cases value with
        | number x =>
          show (if (x == .nan || Binary64.lt x (.ofRat 1)) = true then [] else _) = writtenIf name (if (Binary64.lt x (.ofRat 1) || x == .nan) = true then none else _)
          rw [Bool.or_comm]; split <;> rfl
        | _ => first | rfl | cases this
      · cases value with
        | number x => have e : (if _ then none else _) = some s := e; split at e; · cases e
                      · exact kept_text h s e
        | _ => cases e
    | false =>
    cases r : isOneOf name numbers with
    | true =>
      have := number (by rw [Server.isOneOf_append, r, Bool.or_true])
      refine ⟨?_, safe_of (by decide) r, fun h s e => ?_⟩
      · cases value with
        | number x => show (if (x == .nan) = true then [] else _) = writtenIf name (if (x == .nan) = true then none else _); split <;> rfl
        | _ => first | rfl | cases this
      · cases value with
        | number x => have e : (if _ then none else _) = some s := e; split at e; · cases e
                      · exact kept_text h s e
        | _ => cases e
    | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases k : isOfHandler name with
    | true => simp
    | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases safe : isSafeName (aliasOf name) with
    | false => simp
    | true =>
      refine ⟨?_, safe, fun h s e => ?_⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]; split <;> rfl
      · have e : (if _ then value.anyText? else value.text?) = some s := e
        split at e
        · exact kept_any h s e
        · exact kept_text h s e

/-- A server writes nothing for a property, or one attribute. And when it's the same one in a browser, React sets this one there. -/
theorem attributeOf_is {tag name : Units} {value : Value} (plain : isPlainAttribute name value = true) (kept : isKept (value.anyText?.getD []) = true) :
    (attributeOf tag name value = [] ∧ (isSameAttribute name value = true → attributeFor tag name value = [])) ∨
    ∃ n s, attributeOf tag name value = written n s ∧ isSafeName n = true ∧ (∀ u ∈ s, u ≠ 0 ∧ u ≠ 0x0D) ∧
      (isSameAttribute name value = true → attributeFor tag name value = [{ name := n.map small, value := s }]) := by
  by_cases some_ : value = .nothing
  · subst some_; exact .inl ⟨rfl, fun _ => attributeFor_nothing tag name⟩
  have way := attributeOf_way (tag := tag) plain some_
  -- where nothing is written for a name, there can be an empty address of a link all the same
  have empty (h : attributeText name value = []) : attributeOf tag name value = [] ∨ name = ("href" : Units) := by
    unfold attributeOf
    split
    · split
      · next e => exact .inr (LawfulBEq.eq_of_beq (Bool.and_eq_true_iff.1 e).2)
      · exact .inl h
    · exact .inl h
  have same (h : isSameAttribute name value = true) : attributeText name value = [] ∨ isOneOf name onlyWritten = false ∧ (wayOf name).all (·.space.isNone) = true := by simpa [isSameAttribute] using h
  unfold attributeFor
  cases hw : wayOf name with
  | none =>
    rw [hw] at way
    cases only : isOneOf name onlyWritten with
    | false => exact .inl ⟨way only, fun _ => rfl⟩
    | true =>
      -- these are for a server alone
      have link : name ≠ ("href" : Units) := by rintro rfl; cases hw
      have never (w : Units) (e : attributeOf tag name value = w) (h : w ≠ []) : ¬ isSameAttribute name value = true := fun hs => by
        rcases same hs with hs | ⟨hs, -⟩
        · exact h (e ▸ (empty hs).resolve_right link)
        · rw [only] at hs; cases hs
      have one (n : Units) (t : Option Units) (e : attributeOf tag name value = writtenIf n t) (safe : isSafeName n = true) (k : ∀ s, t = some s → isKept s = true) :
          (attributeOf tag name value = [] ∧ (isSameAttribute name value = true → ([] : List Attribute) = [])) ∨
          ∃ n s, attributeOf tag name value = written n s ∧ isSafeName n = true ∧ (∀ u ∈ s, u ≠ 0 ∧ u ≠ 0x0D) ∧
            (isSameAttribute name value = true → ([] : List Attribute) = [{ name := n.map small, value := s }]) := by
        cases t with
        | none => exact .inl ⟨e, fun _ => rfl⟩
        | some s => exact .inr ⟨n, s, e, safe, isKept_iff.1 (k s rfl), fun h => absurd h (never _ e nofun)⟩
      rw [Server.isOneOf_iff] at only
      obtain ⟨n, mem, rfl⟩ := only
      have given := attributeOf_plain (tag := tag) link some_
      simp only [onlyWritten, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl
      · exact one "multiple" _ (given.trans (flag_written _ value)) (by decide) kept_flag
      · exact one "muted" _ (given.trans (flag_written _ value)) (by decide) kept_flag
      · exact one "autofocus" _ (given.trans (flag_written _ value)) (by decide) kept_flag
      · exact one "innerText" _ (given.trans rfl) (by decide) (kept_text kept)
      · exact one "textContent" _ (given.trans rfl) (by decide) (kept_text kept)
  | some w =>
    rw [hw] at way
    obtain ⟨is, safe, k⟩ := way
    cases ht : w.text tag value with
    | none => exact .inl ⟨by rw [is, ht]; rfl, fun _ => by simp only [ht]⟩
    | some s =>
      rw [ht] at is
      refine .inr ⟨w.name, s, is, safe, isKept_iff.1 (k kept s ht), fun h => ?_⟩
      have none_ : w.space = none := by
        rcases same h with h | ⟨-, h⟩
        · rcases empty h with h | rfl
          · rw [is] at h; cases h
          · cases hw; rfl
        · rw [hw] at h; simpa using h
      simp [Way.target, none_, ht]

theorem mem_attributeFor {tag name : Units} {value : Value} {a : Attribute} (h : a ∈ attributeFor tag name value) : targetOf name = some a.name := by
  unfold attributeFor at h
  unfold targetOf
  cases hw : wayOf name with
  | none => rw [hw] at h; cases h
  | some w =>
    rw [hw] at h
    simp only at h
    split at h
    · cases List.mem_singleton.1 h; rfl
    · cases h

/-- None of these attributes is one that these properties are for. -/
def Others (as : List Attribute) (ps : List (Units × Value)) : Prop := ∀ a ∈ as, ∀ p ∈ ps, targetOf p.1 ≠ some a.name

theorem Others.next {tag : Units} {as : List Attribute} {p : Units × Value} {ps : List (Units × Value)} (h : Others as (p :: ps)) (apart : Apart (p :: ps)) :
    Others (as ++ attributeFor tag p.1 p.2) ps := by
  intro a ha q hq e
  rcases List.mem_append.1 ha with ha | ha
  · exact h a ha q (List.mem_cons_of_mem _ hq) e
  · have := apart.only (isFor_of (mem_attributeFor ha) p.2) q hq
    rw [isFor, e] at this; simp at this

theorem on_new {c : Change} : ∀ {as : List Attribute}, (∀ a ∈ as, a.name ≠ c.target) → c.on as = as ++ c.on []
  | [], _ => rfl
  | a :: as, h => by
    have rest := on_new (c := c) (as := as) fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ne := h a List.mem_cons_self
    cases c with
    | set name value => simp_all [Change.on, setAttribute, setFirst, Change.target]
    | setNS space name value => simp_all [Change.on, setAttributeNS, setFirst, Change.target]
    | remove name => simp_all [Change.on, removeAttribute, Change.target]

/-- The attributes of an element stand in the order of its properties. -/
theorem attributesOf_is {tag : Units} : ∀ {ps : List (Units × Value)} {as : List Attribute}, Apart ps → Others as ps →
    onAll (initialChanges tag ps) as = as ++ ps.flatMap fun p => attributeFor tag p.1 p.2
  | [], as, _, _ => (List.append_nil as).symm
  | p :: ps, as, apart, others => by
    have ih := attributesOf_is (tag := tag) (ps := ps) apart.tail (others.next (tag := tag) apart)
    rw [List.append_assoc] at ih
    rw [List.flatMap_cons, ← ih]
    unfold initialChanges
    rw [List.filterMap_cons]
    cases hn : isNothing p.2 with
    | true =>
      have : p.2 = .nothing := by cases h : p.2 <;> rw [h] at hn <;> first | rfl | cases hn
      rw [this, attributeFor_nothing, List.append_nil]; rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hc : setProp tag p.1 p.2 with
      | none => rw [attributeFor_none hc p.2, List.append_nil]
      | some c =>
        have : c.on as = as ++ attributeFor tag p.1 p.2 := by
          rw [on_new fun a ha e => others a ha p List.mem_cons_self (by rw [target_setProp hc, e])]
          exact congrArg (as ++ ·) ((congrArg c.on (attributeFor_nothing tag p.1).symm).trans (setProp_on hc .nothing))
        show onAll _ (c.on as) = _
        rw [this]

/-- The attributes of a start tag. -/
theorem reads_attributes {tag : Units} {os : List Open} : ∀ {ps : List (Units × Value)} {o : Open}, ps.all (fun a => isPlainAttribute a.1 a.2) = true →
    ps.all (fun a => isKept (a.2.anyText?.getD [])) = true → ∃ as, Reads (tagged o os) (ps.flatMap fun a => attributeOf tag a.1 a.2) (tagged { o with attributes := as } os) ∧
      (ps.all (fun a => isSameAttribute a.1 a.2) = true → Apart ps → Others o.attributes ps → as = o.attributes ++ ps.flatMap fun p => attributeFor tag p.1 p.2)
  | [], o, _, _ => ⟨o.attributes, .refl _, fun _ _ _ => (List.append_nil _).symm⟩
  | p :: ps, o, plain, kept => by
    rw [List.all_cons, Bool.and_eq_true] at plain kept
    rw [List.flatMap_cons, List.flatMap_cons, List.all_cons]
    rcases attributeOf_is (tag := tag) plain.1 kept.1 with ⟨a, b⟩ | ⟨n, s, a, safe, k, b⟩
    · obtain ⟨as, reads, is⟩ := reads_attributes (tag := tag) (os := os) (ps := ps) (o := o) plain.2 kept.2
      refine ⟨as, by rw [a]; exact reads, fun same apart others => ?_⟩
      rw [Bool.and_eq_true] at same
      rw [b same.1, List.nil_append]; exact is same.2 apart.tail fun a ha q hq => others a ha q (List.mem_cons_of_mem _ hq)
    · obtain ⟨as, reads, is⟩ := reads_attributes (tag := tag) (os := os) (ps := ps) (o := o.with (n.map small) s) plain.2 kept.2
      refine ⟨as, ?_, fun same apart others => ?_⟩
      · rw [a]
        have : ({ o.with (n.map small) s with attributes := as } : Open) = { o with attributes := as } := by unfold Open.with; split <;> rfl
        exact (reads_attribute safe k).trans (this ▸ reads)
      · rw [Bool.and_eq_true] at same
        have b := b same.1
        have : o.with (n.map small) s = { o with attributes := o.attributes ++ attributeFor tag p.1 p.2 } := by
          unfold Open.with
          rw [b, ite_eq_right]
          simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and]
          have mem := mem_attributeFor (tag := tag) (value := p.2) (a := { name := n.map small, value := s }) (by rw [b]; exact List.mem_cons_self)
          exact fun a ha e => others a ha p List.mem_cons_self (by rw [mem, e])
        rw [this] at is
        rw [← List.append_assoc]; exact is same.2 apart.tail (others.next apart)

/-! ## Tags -/

/-- The next letter of a tag goes on it, also as the small one, and has no other meaning for the parser. -/
theorem valid_next {w : Units} {u : Nat} {us : Units} (h : isValidTag (w ++ u :: us) = true) :
    isValidTag (w ++ [u]) = true ∧ isValidTag ((w ++ [small u]) ++ us) = true ∧ u ≠ 0x0D ∧ u ≠ 0x20 ∧ u ≠ 0x2F ∧ u ≠ 0x3E := by
  have kept : small u = u ∨ isLower (small u) = true := by
    unfold small; split
    · next h => right; simp only [isUpper, isLower, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; omega
    · exact .inl rfl
  have plain (p : (isUpper u || isLower u || isDigit u || u == 0x3A || u == 0x5F || u == 0x2E || u == 0x2D) = true) : u ≠ 0x0D ∧ u ≠ 0x20 ∧ u ≠ 0x2F ∧ u ≠ 0x3E := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd p (by decide)
  cases w with
  | nil =>
    simp only [List.nil_append, List.cons_append, isValidTag, List.all_nil, Bool.and_true, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ⟨?_, h.2⟩, plain (by simp only [h.1, Bool.true_or])⟩
    rcases kept with e | e
    · rw [e]; exact h.1
    · rw [e, Bool.or_true]
  | cons v w =>
    simp only [List.cons_append, isValidTag, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h ⊢
    obtain ⟨a, b, c, d⟩ := h
    refine ⟨⟨a, b, c⟩, ⟨a, ⟨b, ?_⟩, d⟩, plain c⟩
    rcases kept with e | e
    · rw [e]; exact c
    · simp only [e, Bool.or_true, Bool.true_or]

theorem reads_startTag {stack : List Open} : ∀ (us w : Units), isValidTag (w ++ us) = true → Reads { at_ := .startTag w, stack } us { at_ := .startTag (w ++ us.map small), stack }
  | [], w, _ => by rw [List.map_nil, List.append_nil]; exact .refl _
  | u :: us, w, h => by
    obtain ⟨here, h, a, b, c, d⟩ := valid_next h
    have rest := reads_startTag (stack := stack) us (w ++ [small u]) h
    rw [List.append_assoc] at rest
    exact .cons a (by simp [step, b, c, d, here]) rest

theorem reads_endTag {stack : List Open} : ∀ (us w : Units), isValidTag (w ++ us) = true → Reads { at_ := .endTag w, stack } us { at_ := .endTag (w ++ us.map small), stack }
  | [], w, _ => by rw [List.map_nil, List.append_nil]; exact .refl _
  | u :: us, w, h => by
    obtain ⟨here, h, a, -, -, d⟩ := valid_next h
    have rest := reads_endTag (stack := stack) us (w ++ [small u]) h
    rw [List.append_assoc] at rest
    exact .cons a (by simp [step, d, here]) rest

/-- What a letter isn't. -/
theorem letter_plain {u : Nat} (h : (isUpper u || isLower u) = true) : u ≠ 0x0D ∧ u ≠ 0x21 ∧ u ≠ 0x2F := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd h (by decide)

theorem reads_open {o : Open} {os : List Open} {tag : Units} (valid : isValidTag tag = true) : Reads (inside o os) (("<" : Units) ++ tag) { at_ := .startTag (tag.map small), stack := o :: os } := by
  cases tag with
  | nil => cases valid
  | cons u us =>
    have hu := (Bool.and_eq_true_iff.1 valid).1
    have p := letter_plain hu
    have first : Reads (inside o os) ("<" : Units) { at_ := .tagOpen, stack := o :: os } := .unit (by decide) rfl
    exact first.trans (.cons p.1 (by simp [step, p, hu]) (reads_startTag us [small u] (valid_next (w := []) valid).2.1))

/-- Behind its name a start tag goes on as it does behind an attribute. -/
theorem behind_name {name : Units} {stack : List Open} {u : Nat} {us : Units} (h : u = 0x20 ∨ u = 0x2F ∨ u = 0x3E) :
    run { at_ := .startTag name, stack } (u :: us) = run (tagged { tag := name } stack) (u :: us) := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- The end tag of the element that is open. -/
theorem reads_close {o p : Open} {os : List Open} {tag : Units} (valid : isValidTag tag = true) (is : o.tag = tag.map small) :
    Reads (inside o (p :: os)) (("</" : Units) ++ tag ++ (">" : Units)) (inside { p with children := .element o.tag o.attributes o.children.reverse :: p.children } os) := by
  have first : Reads (inside o (p :: os)) ("</" : Units) { at_ := .endTag [], stack := o :: p :: os } := fun _ => rfl
  refine (first.trans (reads_endTag tag [] valid)).trans (.unit (by decide) ?_)
  rw [List.nil_append, ← is]
  exact (rfl : _ = State.finish { at_ := .endTag o.tag, stack := o :: p :: os } o.tag).trans (by simp [State.finish, inside])

/-- The attributes of a start tag as they are written begin with a space, when there are any. -/
theorem attributes_begin {tag : Units} : ∀ {ps : List (Units × Value)}, ps.all (fun a => isPlainAttribute a.1 a.2) = true → ps.all (fun a => isKept (a.2.anyText?.getD [])) = true →
    (ps.flatMap fun a => attributeOf tag a.1 a.2) = [] ∨ ∃ us, (ps.flatMap fun a => attributeOf tag a.1 a.2) = 0x20 :: us
  | [], _, _ => .inl rfl
  | p :: ps, plain, kept => by
    rw [List.all_cons, Bool.and_eq_true] at plain kept
    rw [List.flatMap_cons]
    rcases attributeOf_is (tag := tag) plain.1 kept.1 with ⟨a, -⟩ | ⟨n, s, a, -⟩
    · rw [a]; exact attributes_begin plain.2 kept.2
    · rw [a]; exact .inr ⟨_, rfl⟩

/-- A start tag up to its end, with the attributes that the parser gets. -/
theorem reads_start {tag : Units} {ps : List (Units × Value)} (valid : isValidTag tag = true) (small_ : tag.map small = tag) (plain : ps.all (fun a => isPlainAttribute a.1 a.2) = true)
    (kept : ps.all (fun a => isKept (a.2.anyText?.getD [])) = true) (o : Open) (os : List Open) :
    ∃ as, (∀ u us, u = 0x2F ∨ u = 0x3E → run (inside o os) ((("<" : Units) ++ tag ++ ps.flatMap fun a => attributeOf tag a.1 a.2) ++ u :: us) =
        run (tagged { tag, attributes := as } (o :: os)) (u :: us)) ∧
      (ps.all (fun a => isSameAttribute a.1 a.2) = true → Apart ps → as = attributesOf tag ps) := by
  obtain ⟨as, reads, is⟩ := reads_attributes (tag := tag) (os := o :: os) (o := { tag }) plain kept
  refine ⟨as, fun u us h => ?_, fun same apart => ?_⟩
  · rw [List.append_assoc, reads_open valid, small_, ← reads]
    rcases attributes_begin (tag := tag) plain kept with e | ⟨vs, e⟩
    · rw [e]; exact behind_name (.inr h)
    · rw [e]; exact behind_name (.inl rfl)
  · have none_ : Others [] ps := fun _ h => nomatch h
    exact (is same apart none_).trans (attributesOf_is (as := []) apart none_).symm

/-- A line break is passed over only where it comes first. -/
theorem skips_none {stack : List Open} {u : Nat} (h : u ≠ 0x0A) (h' : u ≠ 0x0D) (us : Units) : run { at_ := .data true, stack } (u :: us) = run { at_ := .data, stack } (u :: us) := by
  rw [run_cons h', run_cons h']
  have : step { at_ := .data true, stack } u = step { at_ := .data, stack } u := by
    simp only [step, State.add]
    split
    · rfl
    · split
      · rfl
      · cases stack with
        | nil => rfl
        | cons o os => simp [h]
  rw [this]

/-! ## Nodes beside each other -/

/-- Whether a text is last of these nodes, or of what is before them when there are none. -/
def endsText (after : Bool) : List Node → Bool
  | [] => after
  | .text _ :: ns => endsText true ns
  | .element .. :: ns => endsText false ns

theorem withComments_append : ∀ (ns ms : List Node) (after : Bool), withComments after (ns ++ ms) = withComments after ns ++ withComments (endsText after ns) ms
  | [], _, _ => by simp [withComments, endsText]
  | .text s :: ns, ms, after => by simp only [List.cons_append, withComments, withComments_append ns ms true, endsText, List.append_assoc]
  | .element a b c :: ns, ms, after => by simp only [List.cons_append, withComments, withComments_append ns ms false, endsText]

theorem endsText_append : ∀ (ns ms : List Node) (after : Bool), endsText after (ns ++ ms) = endsText (endsText after ns) ms
  | [], _, _ => rfl
  | .text _ :: ns, ms, _ => endsText_append ns ms true
  | .element .. :: ns, ms, _ => endsText_append ns ms false

/-! ## Trees -/

/-- What the parser does with the text that a server writes for some nodes: they come behind what is in the element, and a text that is last is known to be. The text doesn't begin with U+000D. -/
structure Takes (o : Open) (os : List Open) (after : Bool) (text : Units × Bool) (ns : List Node) : Prop where
  reads : Reads (inside o os) text.1 (inside { o with children := (withComments after ns).reverse ++ o.children } os)
  last : text.2 = endsText after ns
  new : text.2 = false → NoText ((withComments after ns).reverse ++ o.children)
  begins : text.1.head? ≠ some 0x0D

theorem Takes.none {o : Open} {os : List Open} {after : Bool} (new : after = false → NoText o.children) : Takes o os after ([], after) [] :=
  ⟨.refl _, rfl, new, nofun⟩

theorem Takes.text {o : Open} {os : List Open} {after : Bool} {s : Units} (new : after = false → NoText o.children) (kept : ∀ u ∈ s, u ≠ 0 ∧ u ≠ 0x0D) (fits : s.all (holds o.tag) = true) :
    Takes o os after (textPiece after s) (textNode s) := by
  unfold textPiece textNode
  cases s with
  | nil => exact .none new
  | cons u s =>
    have h : ∀ v ∈ u :: s, (v ≠ 0 ∧ v ≠ 0x0D) ∧ holds o.tag v = true := fun v hv => ⟨kept v hv, List.all_eq_true.1 fits v hv⟩
    have first : (escape (u :: s)).head? ≠ some 0x0D := by
      have : escape (u :: s) = Facts.escapeUnit u ++ escape s := rfl
      rw [this]
      cases e : Facts.isEscaped u with
      | true => obtain ⟨name, -, e⟩ := isEscaped_cases e; rw [e]; simp
      | false => rw [Facts.escapeUnit_plain e]; simpa using (kept u List.mem_cons_self).2
    cases after with
    | true =>
      have text := reads_text (o := { o with children := .comment :: o.children }) (os := os) (List.cons_ne_nil _ _) (fun _ _ e => nomatch e) h
      exact ⟨reads_comment.trans text, rfl, nofun, (by decide : some 0x3C ≠ some 0x0D)⟩
    | false => exact ⟨reads_text (List.cons_ne_nil _ _) (new rfl) h, rfl, nofun, first⟩

theorem number_kept (x : Binary64) : ∀ u ∈ numberText x, u ≠ 0 ∧ u ≠ 0x0D := fun u hu =>
  (by decide : ∀ u ∈ Facts.numberCharacters, u ≠ 0 ∧ u ≠ 0x0D) u (Facts.numberUnits_characters (M := EcmaEngine.model .v8) x u hu)

theorem Takes.append {o : Open} {os : List Open} {after : Bool} {a b : Units × Bool} {ns ms : List Node} (h : Takes o os after a ns)
    (h' : Takes { o with children := (withComments after ns).reverse ++ o.children } os a.2 b ms) : Takes o os after (a.1 ++ b.1, b.2) (ns ++ ms) := by
  have e : (withComments after (ns ++ ms)).reverse ++ o.children = (withComments a.2 ms).reverse ++ ((withComments after ns).reverse ++ o.children) := by
    rw [withComments_append, h.last, List.reverse_append, List.append_assoc]
  refine ⟨?_, by rw [endsText_append, ← h.last]; exact h'.last, by rw [e]; exact h'.new, ?_⟩
  · rw [e]; exact h.reads.trans h'.reads
  · rw [List.head?_append]
    cases ha : a.1.head? with
    | none => exact h'.begins
    | some u => intro e; exact h.begins (by rw [ha]; exact e)


/-- What the parser has read up to the end of a start tag. -/
def Starts (o : Open) (os : List Open) (tag start : Units) (as : List Attribute) : Prop :=
  ∀ u us, u = 0x2F ∨ u = 0x3E → run (inside o os) (start ++ u :: us) = run (tagged { tag, attributes := as } (o :: os)) (u :: us)

/-- An element that can have no content. -/
theorem Takes.closed {o : Open} {os : List Open} {after : Bool} {tag start : Units} {as : List Attribute} (starts : Starts o os tag start as) (into : comesInto ((o :: os).map (·.tag)) tag = true)
    (isVoid : isOneOf tag voidTags = true) (begins : start.head? = some 0x3C) : Takes o os after (start ++ ("/>" : Units), false) [.element tag as []] := by
  refine ⟨fun us => ?_, rfl, fun _ _ _ e => (nomatch e), by rw [List.head?_append, begins]; exact nofun⟩
  rw [List.append_assoc]
  refine (starts _ ((">" : Units) ++ us) (.inl rfl)).trans ?_
  have : Reads (tagged { tag, attributes := as } (o :: os)) ("/>" : Units) (inside { o with children := .element tag as [] :: o.children } os) := by
    refine .cons (by decide) rfl (.unit (by decide) ?_)
    exact (rfl : _ = State.start { at_ := .closing _, stack := o :: os } _).trans (by simp only [State.start, into, isVoid]; rfl)
  exact this us

/-- An element with an end. -/
theorem Takes.element {o : Open} {os : List Open} {after : Bool} {tag start : Units} {as : List Attribute} (starts : Starts o os tag start as) (into : comesInto ((o :: os).map (·.tag)) tag = true)
    (isVoid : isOneOf tag voidTags = false) (head : start.head? = some 0x3C) (valid : isValidTag tag = true) (small_ : tag.map small = tag)
    {line : Bool} {inner : Units × Bool} {ns : List Node} (content : Takes { tag, attributes := as } (o :: os) false inner ns)
    (begins : isOneOf tag ["pre", "listing"] = true → line = true ∨ inner.1.head? ≠ some 0x0A) (without : line = true → isOneOf tag ["pre", "listing"] = true) :
    Takes o os after (start ++ (">" : Units) ++ (if line then ("\n" : Units) else []) ++ inner.1 ++ ("</" : Units) ++ tag ++ (">" : Units), false) [.element tag as ns] := by
  refine ⟨fun us => ?_, rfl, fun _ _ _ e => (nomatch e), by simp only [List.append_assoc]; rw [List.head?_append, head]; exact nofun⟩
  simp only [List.append_assoc]
  refine (starts _ ((if line then ("\n" : Units) else []) ++ (inner.1 ++ (("</" : Units) ++ (tag ++ ((">" : Units) ++ us))))) (.inr rfl)).trans ?_
  -- the end of the start tag
  have opened : step (tagged { tag, attributes := as } (o :: os)) 0x3E = some { at_ := .data (isOneOf tag ["pre", "listing"]), stack := { tag, attributes := as } :: o :: os } :=
    (rfl : _ = State.start _ _).trans (by simp only [State.start, tagged, into, isVoid]; rfl)
  rw [run_cons (by decide), opened, Option.bind_some]
  -- a line break that goes
  have same : run { at_ := .data (isOneOf tag ["pre", "listing"]), stack := { tag, attributes := as } :: o :: os }
      ((if line then ("\n" : Units) else []) ++ (inner.1 ++ (("</" : Units) ++ (tag ++ ((">" : Units) ++ us))))) =
        run (inside { tag, attributes := as } (o :: os)) (inner.1 ++ (("</" : Units) ++ (tag ++ ((">" : Units) ++ us)))) := by
    cases isPre : isOneOf tag ["pre", "listing"] with
    | false =>
      have : line = false := by cases line with | false => rfl | true => rw [without rfl] at isPre; cases isPre
      rw [this]; rfl
    | true =>
      cases line with
      | true => exact run_cons (by decide) _
      | false =>
        have first := (begins isPre).resolve_left nofun
        cases hi : inner.1 with
        | nil => exact skips_none (by decide) (by decide) _
        | cons u rest =>
          have other := content.begins
          rw [hi] at first other
          exact skips_none (by simpa using first) (by simpa using other) _
  rw [same, content.reads]
  have close := reads_close (o := { tag, attributes := as, children := (withComments false ns).reverse }) (p := o) (os := os) (tag := tag) valid small_.symm us
  simp only [List.append_assoc, List.reverse_reverse] at close
  simpa [withComments, Node.item] using close

/-- What the parser makes of a tree: the nodes of the tree with some attributes, and with the right ones where these are the same in a browser. -/
structure Makes (t : Tree) (ms ns : List Node) : Prop where
  outline : outlineOf ns = outlineOf ms
  same : t.Proper → t.hasSameAttributes = true → ns = ms

mutual
/-- spec 031 FR9: the parser reads what a server writes for a tree as the nodes of the tree. -/
theorem takes_piece : ∀ (t : Tree) (after : Bool) {o : Open} {os : List Open}, t.isDescribed = true → t.fits ((o :: os).map (·.tag)) = true → (after = false → NoText o.children) →
    ∃ ns, Takes o os after (piece after t) ns ∧ Makes t (nodes t) ns
  | .nothing, after, _, _, _, _, new | .bool _, after, _, _, _, _, new => by unfold piece nodes; exact ⟨[], .none new, rfl, fun _ _ => rfl⟩
  | .text s, after, _, _, _, fits, new => by
    unfold Tree.fits at fits; unfold piece nodes
    obtain ⟨kept, fits⟩ := Bool.and_eq_true_iff.1 fits
    exact ⟨_, .text new (isKept_iff.1 kept) fits, rfl, fun _ _ => rfl⟩
  | .number x, after, _, _, _, fits, new => by unfold Tree.fits at fits; unfold piece nodes; exact ⟨_, .text new (number_kept x) fits, rfl, fun _ _ => rfl⟩
  | .fragment key content, after, _, _, described, fits, new => by
    unfold Tree.isDescribed at described; unfold Tree.fits at fits; unfold piece nodes
    obtain ⟨ns, takes, outline, same⟩ := takes_piece content after described fits new
    exact ⟨ns, takes, outline, fun proper h => same (by unfold Tree.Proper at proper; exact proper) (by unfold Tree.hasSameAttributes at h; exact h)⟩
  | .list items, after, _, _, described, fits, new => by
    unfold Tree.isDescribed at described; unfold Tree.fits at fits; unfold piece nodes
    obtain ⟨ns, takes, outline, same⟩ := takes_pieces items after described fits new
    exact ⟨ns, takes, outline, fun proper h => same (by unfold Tree.Proper at proper; exact proper.2) (by unfold Tree.hasSameAttributes at h; exact h)⟩
  | .element tag key ps content, after, o, os, described, fits, new => by
    obtain ⟨isPlain, plain, closed, described⟩ := Server.isDescribed_element described
    have valid : isValidTag tag = true := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 isPlain).1).1
    unfold Tree.fits at fits; unfold piece nodes
    simp only [Bool.and_eq_true, beq_iff_eq] at fits
    obtain ⟨⟨⟨⟨small_, into⟩, kept⟩, inner⟩, line⟩ := fits
    -- (of a button, whose attributes a server writes in another order, nothing is said here)
    rw [small_, Server.ordered_other fun e => by rw [e] at into; simp [comesInto, show isOneOf ("button" : Units) unread = true from by decide] at into]
    obtain ⟨as, starts, is⟩ := reads_start valid small_ plain kept o os
    have begins : (("<" : Units) ++ tag ++ ps.flatMap fun a => attributeOf tag a.1 a.2).head? = some 0x3C := rfl
    have attributes (proper : (Tree.element tag key ps content).Proper) (h : (Tree.element tag key ps content).hasSameAttributes = true) : as = attributesOf tag ps := by
      unfold Tree.Proper at proper; unfold Tree.hasSameAttributes at h
      exact is (Bool.and_eq_true_iff.1 h).1 proper.1
    cases isVoid : isOneOf tag voidTags with
    | true =>
      cases closed isVoid; unfold nodes
      exact ⟨_, .closed starts into isVoid begins, rfl, fun proper h => by rw [attributes proper h]⟩
    | false =>
      obtain ⟨ns, takes, outline, same⟩ := takes_piece content false (o := { tag, attributes := as }) (os := o :: os) described inner fun _ _ _ e => nomatch e
      have := Takes.element (after := after) starts into isVoid begins valid small_ (line := isOneOf tag ["pre", "listing"] && beginsWithLine content) takes
        (fun isPre => by
          rw [isPre] at line ⊢
          cases h : beginsWithLine content with
          | true => exact .inl rfl
          | false => rw [h] at line; exact .inr (by simpa [html] using line))
        fun h => (Bool.and_eq_true_iff.1 h).1
      refine ⟨_, by simpa [List.append_assoc] using this, by simp only [outlineOf, Node.outline, outline], fun proper h => ?_⟩
      rw [attributes proper h, same (by unfold Tree.Proper at proper; exact proper.2) (by unfold Tree.hasSameAttributes at h; exact (Bool.and_eq_true_iff.1 h).2)]
theorem takes_pieces : ∀ (ts : List Tree) (after : Bool) {o : Open} {os : List Open}, areDescribed ts = true → allFit ((o :: os).map (·.tag)) ts = true → (after = false → NoText o.children) →
    ∃ ns, Takes o os after (pieces after ts) ns ∧ outlineOf ns = outlineOf (nodesOf ts) ∧ (AreProper ts → haveSameAttributes ts = true → ns = nodesOf ts)
  | [], after, _, _, _, _, new => by unfold pieces nodesOf; exact ⟨[], .none new, rfl, fun _ _ => rfl⟩
  | t :: ts, after, o, os, described, fits, new => by
    unfold areDescribed at described; unfold allFit at fits; unfold pieces nodesOf
    obtain ⟨d, ds⟩ := Bool.and_eq_true_iff.1 described
    obtain ⟨f, fs⟩ := Bool.and_eq_true_iff.1 fits
    obtain ⟨ns, first, outline, same⟩ := takes_piece t after d f new
    obtain ⟨ms, rest, outline', same'⟩ := takes_pieces ts _ (o := { o with children := (withComments after ns).reverse ++ o.children }) (os := os) ds fs first.new
    refine ⟨ns ++ ms, first.append rest, by rw [outlineOf_append, outlineOf_append, outline, outline'], fun proper h => ?_⟩
    unfold AreProper at proper; unfold haveSameAttributes at h
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    rw [same proper.1 a, same' proper.2 b]
end

end Parser

open Parser in
/-- spec 031 FR9: what a server writes for a tree, read by the parser of a browser, is the elements and the texts of the tree, each where it was, with a comment between two texts beside each other. It
speaks of trees whose elements can stand where they are, and whose texts the parser leaves as they are (`Tree.fits`). The attributes are others where only a server writes one, such as `muted`. -/
theorem parse_outline {t : Tree} (described : t.isDescribed = true) (fits : t.fits ["div"] = true) :
    ∃ ns, parse (html t) = some (withComments false ns) ∧ outlineOf ns = outlineOf (nodes t) ∧ (t.Proper → t.hasSameAttributes = true → ns = nodes t) := by
  obtain ⟨ns, takes, outline, same⟩ := takes_piece t false (o := { tag := "div" }) (os := []) described fits fun _ _ _ e => nomatch e
  have h := takes.reads []
  rw [List.append_nil] at h
  refine ⟨ns, ?_, outline, same⟩
  unfold parse
  rw [show run { stack := [{ tag := "div" }] } (html t) = _ from h]
  simp [run, inside]

/-- spec 031 FR9: **what a server writes for a tree, read by the parser of a browser, is the nodes of the tree**, with a comment between two texts beside each other. So nothing of the tree is lost on
the way, and nothing is added. No two properties of an element may be for the same attribute: there the parser takes the first one, and React in a browser the last one. -/
theorem parse_html {t : Tree} (described : t.isDescribed = true) (proper : t.Proper) (fits : t.fits ["div"] = true) (attributes : t.hasSameAttributes = true) :
    parse (html t) = some (withComments false (nodes t)) := by
  obtain ⟨ns, e, -, same⟩ := parse_outline described fits
  rw [e, same proper attributes]

end ReactDom.Page
