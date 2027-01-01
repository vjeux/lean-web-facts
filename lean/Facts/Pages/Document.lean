import Facts.Web.Host
import Facts.Pages.Names

/-!
# What one sees of a document

The document of a page as a text, which is a function of the store: its elements with their attributes, what the controls among them have, and the text in them. Its scripts and its comments
aren't in it, since no browser shows them: two pages with other scripts can look the same.

Where some values are not known, the text has the unknowns in their places (`written_sound`). The elements that a visitor can click are those that aren't hidden by the style sheet that HTML gives every
browser (HTML §15.3.1). A page that has one of its own isn't followed yet, but an element can have an attribute `style`, and then it counts as shown.
-/

namespace Facts.Dom

open Ecma Ecma.Machine

/-! ## The document as a text -/

section
variable {M : Model}

/-- A piece of the text. -/
inductive Piece (S : Sorts) where
  /-- here the start tag of an element begins that can be seen, or something in it -/
  | element (o : Ref)
  /-- what the form of the text asks for -/
  | mark (s : String)
  /-- a name from the document, as it is -/
  | name (v : Val S)
  /-- character data, or the value of an attribute -/
  | data (v : Val S)

/-- What is left to write: pieces, and nodes with all that is in them, each with whether an element around it is hidden. -/
inductive Left (S : Sorts) where
  | pieces (ps : List (Piece S))
  | node (inHidden : Bool) (v : Val S)

abbrev Written (S : Sorts) := List (Piece S) × List (Left S)

/-- What is in a List that a node has. Nothing can be said of the node when something else is there. -/
def listIn (σ : M.Store) (o : Ref) (f : Name) : Option (List (Value M)) := match M.field σ o f with
  | .list r => some (M.elems σ r)
  | .absent => some []
  | _ => none

/-- A name with its prefix, if it has one. -/
def nameOf (σ : M.Store) (o : Ref) : Option (List (Piece M.toSorts)) := match M.field σ o n%"namespace prefix" with
  | .null => some [.name (M.field σ o n%"local name")]
  | .str p => some [.name (.str p), .mark ":", .name (M.field σ o n%"local name")]
  | _ => none

def attributeOf (σ : M.Store) : Value M → Option (List (Piece M.toSorts))
  | .obj a => (nameOf σ a).map fun name => .mark " " :: name ++ [.mark "=\"", .data (M.field σ a n%"value"), .mark "\""]
  | _ => none

def attributesOf (σ : M.Store) : List (Value M) → Option (List (Piece M.toSorts))
  | [] => some []
  | a :: more => match attributeOf σ a, attributesOf σ more with
    | some one, some others => some (one ++ others)
    | _, _ => none

/-- The namespace, unless it is HTML's. -/
def namespaceOf (σ : M.Store) (o : Ref) : Option (List (Piece M.toSorts)) := match M.field σ o n%"namespace" with
  | .null => some [.mark " xmlns=\"\""]
  | .str s => match M.strIs s (M.strLit u%"http://www.w3.org/1999/xhtml") with
    | true => some []
    | false => some [.mark " xmlns=\"", .data (.str s), .mark "\""]
  | _ => none

/-- A mark for what is so, and none for what isn't. -/
def markWhen (s : String) : Value M → Option (List (Piece M.toSorts))
  | .bool true => some [.mark s]
  | .bool false => some []
  | _ => none

/-- What a control has beside its attributes (HTML §4.10.18.1): its value, and whether it is checked or selected. -/
def controlOf (σ : M.Store) (o : Ref) : Option (List (Piece M.toSorts)) :=
  let is (interface : Name) : Bool := !(M.field σ o interface).isAbsent
  match is n%"HTMLInputElement", is n%"HTMLTextAreaElement", is n%"HTMLOptionElement" with
  | true, _, _ => (markWhen " #checked" (M.field σ o n%"checkedness")).map fun checked => [.mark " #value=\"", .data (M.field σ o n%"value"), .mark "\""] ++ checked
  | _, true, _ => some [.mark " #value=\"", .data (M.field σ o n%"raw value"), .mark "\""]
  | _, _, true => markWhen " #selected" (M.field σ o n%"selectedness")
  | _, _, _ => some []

/-! ### What is hidden -/

/-- Whether a value is one of these Strings. Nothing is said of an unknown. -/
def isOneOf (names : List Utf16) : Value M → Option Bool
  | .str s => some (names.any fun name => M.strIs s (M.strLit name))
  | .null => some false
  | _ => none

/-- The attribute of this name in no namespace, if there is one. -/
def findAttribute (σ : M.Store) (name : Utf16) : List (Value M) → Option (Option Ref)
  | [] => some none
  | .obj a :: more => match M.field σ a n%"namespace", isOneOf [name] (M.field σ a n%"local name") with
    | .null, some true => some (some a)
    | .null, some false => findAttribute σ name more
    | .str _, some _ => findAttribute σ name more
    | _, _ => none
  | _ => none

/-- Whether an attribute is there and has one of these values. -/
def hasValue (σ : M.Store) (values : List Utf16) : Option (Option Ref) → Option Bool
  | some (some a) => isOneOf values (M.field σ a n%"value")
  | some none => some false
  | none => none

/-- How an element is shown where a page has no style sheet of its own. -/
inductive Look where
  | shown
  /-- neither it nor what is in it is on the page -/
  | hidden
  | script
deriving DecidableEq

/-- The elements that the browsers' style sheet hides (HTML §15.3.1), and `noscript`, since scripts run. An `area` isn't on the page either, but a click on its image is one on it. -/
def hiddenElements : List Utf16 := [u%"base", u%"basefont", u%"datalist", u%"head", u%"link", u%"meta", u%"noembed", u%"noframes", u%"noscript", u%"param", u%"rp", u%"style", u%"template", u%"title"]

/-- The look of an element of HTML. Its own `style` can show whatever the browsers' style sheet hides, but for an `input` of the type `hidden`. -/
def lookBy (hasStyle isHiddenInput isScript isHiddenElement isHidden : Bool) : Look := match isHiddenInput, hasStyle, isScript with
  | true, _, _ => .hidden
  | false, true, _ => .shown
  | false, false, true => .script
  | false, false, false => match isHiddenElement || isHidden with
    | true => .hidden
    | false => .shown

/-- How an element with these attributes is shown, where enough is known of it. -/
def lookOf (σ : M.Store) (o : Ref) (attributes : List (Value M)) : Option Look :=
  (isOneOf [u%"http://www.w3.org/1999/xhtml"] (M.field σ o n%"namespace")).bind fun isOfHTML => match isOfHTML with
    | false => some .shown
    | true =>
      (findAttribute σ u%"style" attributes).bind fun style => (hasValue σ [u%"hidden"] (findAttribute σ u%"type" attributes)).bind fun isOfHiddenType =>
      (hasValue σ [u%"", u%"hidden"] (findAttribute σ u%"hidden" attributes)).bind fun isHidden => (isOneOf [u%"input"] (M.field σ o n%"local name")).bind fun isInput =>
      (isOneOf [u%"script"] (M.field σ o n%"local name")).bind fun isScript => (isOneOf hiddenElements (M.field σ o n%"local name")).map fun isHiddenElement =>
        lookBy style.isSome (isInput && isOfHiddenType) isScript isHiddenElement isHidden

/-! ### The text -/

/-- What is in the shadow tree of an element, when it has one. -/
def shadowOf (σ : M.Store) (inHidden : Bool) (o : Ref) : Option (List (Left M.toSorts)) := match M.field σ o n%"shadow root" with
  | .null => some []
  | .obj s => (listIn σ s n%"children").map fun vs => .pieces [.mark "<#shadow-root>"] :: vs.map (.node inHidden) ++ [.pieces [.mark "</#shadow-root>"]]
  | _ => none

/-- An element that is no script, as far as its own text goes, and what is in it. -/
def elementOf (σ : M.Store) (isHidden : Bool) (o : Ref) (attributes : List (Value M)) : Option (Written M.toSorts) :=
  match nameOf σ o, namespaceOf σ o, attributesOf σ attributes, controlOf σ o, shadowOf σ isHidden o, listIn σ o n%"children" with
  | some name, some «namespace», some attributes, some control, some shadow, some children =>
    some ((match isHidden with | true => [] | false => [.element o]) ++ .mark "<" :: name ++ «namespace» ++ attributes ++ control ++ [.mark ">"],
      shadow ++ children.map (.node isHidden) ++ [.pieces (.mark "</" :: name ++ [.mark ">"])])
  | _, _, _, _, _, _ => none

/-- A node as far as its own text goes, and what is in it. -/
def nodeOf (σ : M.Store) (inHidden : Bool) : Value M → Option (Written M.toSorts)
  | .obj o =>
    let is (interface : Name) : Bool := !(M.field σ o interface).isAbsent
    match is n%"Element", is n%"CharacterData", is n%"DocumentType" with
    | true, _, _ => match listIn σ o n%"attribute list" with
      | some attributes => match lookOf σ o attributes with
        | some .shown => elementOf σ inHidden o attributes
        | some .hidden => elementOf σ true o attributes
        | some .script => some ([], [])
        | none => none
      | none => none
    | _, true, _ => match is n%"Text", is n%"Comment" || is n%"ProcessingInstruction" with
      | true, _ => some ([.data (M.field σ o n%"data")], [])
      | _, true => some ([], [])
      | _, _ => none
    | _, _, true => some ([.mark "<!DOCTYPE ", .name (M.field σ o n%"name"), .mark ">"], [])
    | _, _, _ => none
  | _ => none

/-- The text of some nodes, one after the other. `fuel` bounds how many nodes and ends of elements there are. -/
def write (σ : M.Store) : (fuel : Nat) → List (Left M.toSorts) → Option (List (Piece M.toSorts))
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, .pieces ps :: more => (write σ n more).map (ps ++ ·)
  | n + 1, .node inHidden v :: more => match nodeOf σ inHidden v with
    | some (ps, inside) => (write σ n (inside ++ more)).map (ps ++ ·)
    | none => none

/-- How many nodes a document can have for the page to go on. -/
def mostNodes : Nat := 1000000

/-- What is in the document `d`. -/
def written (σ : M.Store) (d : Ref) : Option (List (Piece M.toSorts)) := (listIn σ d n%"children").bind fun vs => write σ mostNodes (vs.map (.node false))

/-- The elements of a text that can be clicked, in tree order. -/
def elementsOf {S : Sorts} (ps : List (Piece S)) : List Ref := ps.filterMap fun | .element o => some o | _ => none

/-- The characters that the form of the text has for itself stand in the document's own text as references. -/
def escaped (s : String) : String := String.join (s.toList.map fun c => match c with
  | '&' => "&amp;" | '<' => "&lt;" | '>' => "&gt;" | '"' => "&quot;" | c => c.toString)

def Piece.shown : Piece M.toSorts → String
  | .element _ => ""
  | .mark s => s
  | .name v => match v with | .str s => Web.text s | _ => "?"
  | .data v => match v with | .str s => escaped (Web.text s) | _ => "?"

/-- The document of the page. The host keeps all those that are fully active, and here there is one. -/
def theDocument (s : Web.State M) : Option Ref := s.documents.head?

/-- What one sees of the page's document. -/
def seen (σ : M.Store) (d : Option Ref) : String := match d.bind (written σ) with
  | some ps => String.join (ps.map Piece.shown)
  | none => ""

end

/-! ## With unknowns -/

section
variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-- A piece of the text with its unknowns filled in. -/
def filled (F : Filling M.toSorts) : Piece M.toSorts → Piece M.toSorts
  | .element o => .element (F.addr o)
  | .mark s => .mark s
  | .name v => .name (F.val v)
  | .data v => .data (F.val v)

def filledLeft (F : Filling M.toSorts) : Left M.toSorts → Left M.toSorts
  | .pieces ps => .pieces (ps.map (filled F))
  | .node h v => .node h (F.val v)

theorem map_node (h : Bool) (vs : List (Value M)) : (vs.map F.val).map (Left.node h) = (vs.map (Left.node h)).map (filledLeft F) := by
  rw [List.map_map, List.map_map]; rfl

theorem isOneOf_sound {names : List Utf16} {v : Value M} {b : Bool} (h : isOneOf names v = some b) : isOneOf names (F.val v) = some b := by
  unfold isOneOf at h
  split at h
  · exact h
  · exact h
  · cases h

theorem markWhen_sound {s : String} {v : Value M} {ps : List (Piece M.toSorts)} (h : markWhen s v = some ps) : markWhen s (F.val v) = some (ps.map (filled F)) := by
  unfold markWhen at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h

section
variable (h : Fills M F R) (hR : R σ τ)
include h hR

theorem listIn_sound {o : Ref} {f : Name} {vs : List (Value M)} (hv : listIn σ o f = some vs) (hf : isSecret f = false := by rfl) : listIn τ (F.addr o) f = some (vs.map F.val) := by
  unfold listIn at hv ⊢
  rw [h.plain o f hR hf]
  split at hv
  · next r e => cases hv; rw [e]; exact congrArg some (h.elems r hR)
  · next e => cases hv; rw [e]; rfl
  · cases hv

theorem nameOf_sound {o : Ref} {ps : List (Piece M.toSorts)} (hp : nameOf σ o = some ps) : nameOf τ (F.addr o) = some (ps.map (filled F)) := by
  unfold nameOf at hp ⊢
  rw [h.plain o _ hR, h.plain o _ hR]
  split at hp
  · next e => cases hp; rw [e]; rfl
  · next e => cases hp; rw [e]; rfl
  · cases hp

theorem attributeOf_sound {v : Value M} {ps : List (Piece M.toSorts)} (hp : attributeOf σ v = some ps) : attributeOf τ (F.val v) = some (ps.map (filled F)) := by
  unfold attributeOf at hp
  split at hp
  · next a =>
    obtain ⟨name, hn, rfl⟩ := Option.map_eq_some_iff.1 hp
    simp only [notSecret, Filling.val, attributeOf, nameOf_sound h hR hn, h.said a _ hR, Option.map_some, List.map_cons, List.map_append, List.map_nil, filled, List.cons_append]
  · cases hp

theorem attributesOf_sound : ∀ {vs : List (Value M)} {ps : List (Piece M.toSorts)}, attributesOf σ vs = some ps → attributesOf τ (vs.map F.val) = some (ps.map (filled F))
  | [], _, hp => by cases hp; rfl
  | v :: vs, ps, hp => by
    unfold attributesOf at hp
    split at hp
    · next one others h₁ h₂ =>
      cases hp
      simp only [List.map_cons, attributesOf, attributeOf_sound h hR h₁, attributesOf_sound h₂, List.map_append]
    · cases hp

theorem namespaceOf_sound {o : Ref} {ps : List (Piece M.toSorts)} (hp : namespaceOf σ o = some ps) : namespaceOf τ (F.addr o) = some (ps.map (filled F)) := by
  unfold namespaceOf at hp ⊢
  rw [h.plain o _ hR]
  split at hp
  · next e => cases hp; rw [e]; rfl
  · next s e =>
    rw [e]
    simp only [Filling.val]
    split at hp
    · cases hp; rfl
    · cases hp; rfl
  · cases hp

theorem controlOf_sound {o : Ref} {ps : List (Piece M.toSorts)} (hp : controlOf σ o = some ps) : controlOf τ (F.addr o) = some (ps.map (filled F)) := by
  have is (f : Name) (hf : isSecret f = false) : (!(M.field τ (F.addr o) f).isAbsent) = !(M.field σ o f).isAbsent := by rw [h.plain o f hR hf, F.isAbsent_val]
  simp only [notSecret, controlOf, is]
  simp only [controlOf] at hp
  split at hp
  · obtain ⟨checked, hc, rfl⟩ := Option.map_eq_some_iff.1 hp
    simp only [notSecret, h.said o _ hR, markWhen_sound hc, Option.map_some, List.map_append, List.map_cons, List.map_nil, filled]
  · cases hp; simp only [notSecret, h.said o _ hR, List.map_cons, List.map_nil, filled]
  · rw [h.plain o _ hR]; exact markWhen_sound hp
  · cases hp; rfl

theorem findAttribute_sound {name : Utf16} : ∀ {vs : List (Value M)} {a : Option Ref}, findAttribute σ name vs = some a → findAttribute τ name (vs.map F.val) = some (a.map F.addr)
  | [], _, hp => by cases hp; rfl
  | v :: vs, a, hp => by
    unfold findAttribute at hp
    split at hp
    · next e => cases e
    · next b more e =>
      cases e
      simp only [notSecret, List.map_cons, Filling.val, findAttribute, h.said b _ hR]
      split at hp
      · next e₁ e₂ => cases hp; rw [e₁, isOneOf_sound e₂]; rfl
      · next e₁ e₂ => rw [e₁, isOneOf_sound e₂]; exact findAttribute_sound hp
      · next e₁ e₂ => rw [e₁, isOneOf_sound e₂]; exact findAttribute_sound hp
      · cases hp
    · cases hp

theorem hasValue_sound {values : List Utf16} {a : Option (Option Ref)} {b : Bool} (hp : hasValue σ values a = some b) : hasValue τ values (a.map (·.map F.addr)) = some b := by
  unfold hasValue at hp
  split at hp
  · simp only [notSecret, Option.map_some, hasValue, h.said _ _ hR]; exact isOneOf_sound hp
  · exact hp
  · cases hp

theorem shadowOf_sound {o : Ref} {b : Bool} {ls : List (Left M.toSorts)} (hp : shadowOf σ b o = some ls) : shadowOf τ b (F.addr o) = some (ls.map (filledLeft F)) := by
  unfold shadowOf at hp ⊢
  rw [h.plain o _ hR]
  split at hp
  · next e => cases hp; rw [e]; rfl
  · next s e =>
    obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.1 hp
    rw [e]
    simp only [Filling.val, listIn_sound h hR hv, Option.map_some, map_node, List.map_cons, List.map_append, List.map_nil, filledLeft, filled]
  · cases hp

theorem lookOf_sound {o : Ref} {vs : List (Value M)} {l : Look} (hp : lookOf σ o vs = some l) : lookOf τ (F.addr o) (vs.map F.val) = some l := by
  unfold lookOf at hp ⊢
  obtain ⟨isOfHTML, h₁, hp⟩ := Option.bind_eq_some_iff.1 hp
  rw [h.plain o _ hR, isOneOf_sound h₁]
  cases isOfHTML with
  | false => exact hp
  | true =>
    obtain ⟨style, h₂, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨isOfHiddenType, h₃, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨isHidden, h₄, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨isInput, h₅, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨isScript, h₆, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨isHiddenElement, h₇, rfl⟩ := Option.map_eq_some_iff.1 hp
    have value {name : Utf16} {values : List Utf16} {b : Bool} (hv : hasValue σ values (findAttribute σ name vs) = some b) :
        hasValue τ values (findAttribute τ name (vs.map F.val)) = some b := by
      cases ha : findAttribute σ name vs with
      | none => rw [ha] at hv; cases hv
      | some a =>
        rw [ha] at hv
        rw [findAttribute_sound h hR ha]
        exact hasValue_sound h hR hv
    simp only [Option.bind_some, findAttribute_sound h hR h₂, value h₃, value h₄]
    rw [h.plain o _ hR, isOneOf_sound h₅, isOneOf_sound h₆, isOneOf_sound h₇]
    simp only [Option.bind_some, Option.map_some, Option.isSome_map]

theorem elementOf_sound {b : Bool} {o : Ref} {vs : List (Value M)} {ps : List (Piece M.toSorts)} {ls : List (Left M.toSorts)} (hp : elementOf σ b o vs = some (ps, ls)) :
    elementOf τ b (F.addr o) (vs.map F.val) = some (ps.map (filled F), ls.map (filledLeft F)) := by
  unfold elementOf at hp
  split at hp
  · next name space attributes control shadow children h₁ h₂ h₃ h₄ h₅ h₆ =>
    cases hp
    simp only [elementOf, nameOf_sound h hR h₁, namespaceOf_sound h hR h₂, attributesOf_sound h hR h₃, controlOf_sound h hR h₄, shadowOf_sound h hR h₅, listIn_sound h hR h₆,
      map_node, List.map_cons, List.map_append, List.map_nil, filledLeft, filled, List.cons_append]
    cases b <;> rfl
  · cases hp

theorem nodeOf_sound {b : Bool} {v : Value M} {ps : List (Piece M.toSorts)} {ls : List (Left M.toSorts)} (hp : nodeOf σ b v = some (ps, ls)) :
    nodeOf τ b (F.val v) = some (ps.map (filled F), ls.map (filledLeft F)) := by
  unfold nodeOf at hp
  split at hp
  case h_2 => cases hp
  next o =>
  have is (f : Name) (hf : isSecret f = false) : (!(M.field τ (F.addr o) f).isAbsent) = !(M.field σ o f).isAbsent := by rw [h.plain o f hR hf, F.isAbsent_val]
  simp only [notSecret, Filling.val, nodeOf, is]
  simp only at hp
  split at hp
  · split at hp
    · next vs hv =>
      rw [listIn_sound h hR hv]
      simp only
      split at hp
      · next hl => rw [lookOf_sound h hR hl]; exact elementOf_sound h hR hp
      · next hl => rw [lookOf_sound h hR hl]; exact elementOf_sound h hR hp
      · next hl => cases hp; rw [lookOf_sound h hR hl]; rfl
      · cases hp
    · cases hp
  · split at hp <;> cases hp <;> simp only [notSecret, h.said o _ hR, List.map_cons, List.map_nil, filled]
  · cases hp; simp only [notSecret, h.said o _ hR, List.map_cons, List.map_nil, filled]
  · cases hp

theorem write_sound : ∀ {fuel : Nat} {ls : List (Left M.toSorts)} {ps : List (Piece M.toSorts)}, write σ fuel ls = some ps →
    write τ fuel (ls.map (filledLeft F)) = some (ps.map (filled F))
  | 0, [], _, hp | _ + 1, [], _, hp => by cases hp; rfl
  | 0, _ :: _, _, hp => by cases hp
  | n + 1, .pieces qs :: more, ps, hp => by
    unfold write at hp
    obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.1 hp
    simp only [List.map_cons, filledLeft, write, write_sound hr, Option.map_some, List.map_append]
  | n + 1, .node b v :: more, ps, hp => by
    unfold write at hp
    split at hp
    · next qs inside hv =>
      obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.1 hp
      have := write_sound hr
      rw [List.map_append] at this
      simp only [List.map_cons, filledLeft, write, nodeOf_sound h hR hv, this, Option.map_some, List.map_append]
    · cases hp

/-- The text of the page's document is the one of the run with unknowns, filled in. -/
theorem written_sound {d : Ref} {ps : List (Piece M.toSorts)} (hp : written σ d = some ps) : written τ (F.addr d) = some (ps.map (filled F)) := by
  obtain ⟨vs, hv, hp⟩ := Option.bind_eq_some_iff.1 hp
  simp only [written, listIn_sound h hR hv, Option.bind_some, map_node]
  exact write_sound h hR hp

end

theorem elementsOf_filled (ps : List (Piece M.toSorts)) : elementsOf (ps.map (filled F)) = (elementsOf ps).map F.addr := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold elementsOf at ih ⊢
    cases p <;> simp only [List.map_cons, filled, List.filterMap_cons, ih]

theorem theDocument_eq {O : Outside → Outside → Prop} {s t : Web.State M} (hh : PageFilled F O s t) : theDocument t = (theDocument s).map F.addr := by
  unfold theDocument
  rw [hh.documents, List.head?_map]

/-! ## What one sees -/

/-- A part of what one sees: a text, or a String that isn't known, as a name or as data. -/
inductive Bit where
  | text (s : String)
  | name (r : Ref)
  | data (r : Ref)
deriving DecidableEq

/-- Its text, when the unknowns are these. -/
def Bit.shown (u : Ref → Option (LanguageValue M.toSorts)) : Bit → String
  | .text s => s
  | .name r => Piece.shown (M := M) (.name (((u r).map (·.val)).getD (.sym r)))
  | .data r => Piece.shown (M := M) (.data (((u r).map (·.val)).getD (.sym r)))

/-- One piece as such a part. Of a mark nothing can be seen. -/
def bitOf : Piece M.toSorts → Option Bit
  | .name (.sym r) => some (.name r)
  | .data (.sym r) => some (.data r)
  | .name (.real _) | .data (.real _) => none
  | p => some (.text p.shown)

/-- One more part. Two texts beside each other are one, so it makes no difference in which nodes a text is. -/
def Bit.cons : Bit → List Bit → List Bit
  | .text s, .text t :: bits => .text (s ++ t) :: bits
  | bit, bits => bit :: bits

/-- What one sees of some pieces. -/
def sightOf : List (Piece M.toSorts) → Option (List Bit)
  | [] => some []
  | p :: ps => match bitOf p, sightOf ps with
    | some bit, some bits => some (bit.cons bits)
    | _, _ => none

def textOf (u : Ref → Option (LanguageValue M.toSorts)) (bits : List Bit) : String := String.join (bits.map (Bit.shown u))

theorem bitOf_shown {p : Piece M.toSorts} {bit : Bit} (hb : bitOf p = some bit) : bit.shown F.unknown = (filled F p).shown := by
  have sym (r : Ref) : ((F.unknown r).map (·.val)).getD (.sym r) = F.val (.sym r) ∨ (((F.unknown r).map (·.val)).getD (.sym r) = .sym r ∧ F.val (.sym r) = .sym (F.addr r)) := by
    cases hr : F.unknown r with
    | some w => exact .inl (F.val_sym_unknown hr).symm
    | none => exact .inr ⟨rfl, F.val_sym hr⟩
  cases p with
  | element o => cases hb; rfl
  | mark s => cases hb; rfl
  | name v =>
    cases v with
    | sym r => cases hb; rcases sym r with h | ⟨h, h'⟩ <;> simp only [Bit.shown, filled, h] <;> rw [h'] <;> rfl
    | real x => cases hb
    | _ => cases hb; rfl
  | data v =>
    cases v with
    | sym r => cases hb; rcases sym r with h | ⟨h, h'⟩ <;> simp only [Bit.shown, filled, h] <;> rw [h'] <;> rfl
    | real x => cases hb
    | _ => cases hb; rfl

theorem cons_text (u : Ref → Option (LanguageValue M.toSorts)) (bit : Bit) (bits : List Bit) : textOf u (bit.cons bits) = bit.shown u ++ textOf u bits := by
  unfold Bit.cons textOf
  split
  · simp only [List.map_cons, String.join_cons, Bit.shown, String.append_assoc]
  · rw [List.map_cons, String.join_cons]

theorem sightOf_text : ∀ {ps : List (Piece M.toSorts)} {bits : List Bit}, sightOf ps = some bits → textOf F.unknown bits = String.join ((ps.map (filled F)).map Piece.shown)
  | [], _, h => by cases h; rfl
  | p :: ps, _, h => by
    unfold sightOf at h
    split at h
    · next hb hs => cases h; rw [cons_text, sightOf_text hs, bitOf_shown hb, List.map_cons, List.map_cons, String.join_cons]
    · cases h

/-- What one sees of the page is what is known of it, with the unknowns in their places. -/
theorem seen_sound (h : Fills M F R) (hR : R σ τ) {d : Option Ref} {ps : List (Piece M.toSorts)} {bits : List Bit} (hp : d.bind (written σ) = some ps) (hb : sightOf ps = some bits) :
    seen τ (d.map F.addr) = textOf F.unknown bits := by
  obtain ⟨d, rfl, hp⟩ := Option.bind_eq_some_iff.1 hp
  simp only [seen, Option.map_some, Option.bind_some, written_sound h hR hp, sightOf_text hb]

end

end Facts.Dom
