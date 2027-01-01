import Facts.Web.Host
import Facts.Pages.DomSteps
import Facts.Pages.Waiting

/-!
# The host of the DOM page, with unknowns

The host of a page of lean-web does with unknowns what it does with the values in their place, where its operations have a theorem (`Facts.PageUnder.goes`). Here is the same for
what this page has beside: the document as a text, in which some data can be an unknown, and the visitor who clicks an element of it. So the page is a `Watch`, and certificates
can be checked for it (spec 010 FR2, spec 030 FR13).
-/

namespace Facts.Dom

open Ecma Ecma.Machine

/-! ## The document -/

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
  | .node v => .node (F.val v)

theorem map_node (vs : List (Value M)) : (vs.map F.val).map Left.node = (vs.map Left.node).map (filledLeft F) := by
  rw [List.map_map, List.map_map]; rfl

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

theorem shadowOf_sound {o : Ref} {ls : List (Left M.toSorts)} (hp : shadowOf σ o = some ls) : shadowOf τ (F.addr o) = some (ls.map (filledLeft F)) := by
  unfold shadowOf at hp ⊢
  rw [h.plain o _ hR]
  split at hp
  · next e => cases hp; rw [e]; rfl
  · next s e =>
    obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.1 hp
    rw [e]
    simp only [Filling.val, listIn_sound h hR hv, Option.map_some, map_node, List.map_cons, List.map_append, List.map_nil, filledLeft, filled]
  · cases hp

theorem nodeOf_sound {v : Value M} {ps : List (Piece M.toSorts)} {ls : List (Left M.toSorts)} (hp : nodeOf σ v = some (ps, ls)) :
    nodeOf τ (F.val v) = some (ps.map (filled F), ls.map (filledLeft F)) := by
  unfold nodeOf at hp
  split at hp
  case h_2 => cases hp
  next o =>
  have is (f : Name) (hf : isSecret f = false) : (!(M.field τ (F.addr o) f).isAbsent) = !(M.field σ o f).isAbsent := by rw [h.plain o f hR hf, F.isAbsent_val]
  simp only [notSecret, Filling.val, nodeOf, is]
  simp only at hp
  split at hp
  · split at hp
    · next name space attributes shadow children h₁ h₂ h₃ h₄ h₅ =>
      cases hp
      obtain ⟨vs, hv, h₃⟩ := Option.bind_eq_some_iff.1 h₃
      simp only [nameOf_sound h hR h₁, namespaceOf_sound h hR h₂, listIn_sound h hR hv, Option.bind_some, attributesOf_sound h hR h₃, shadowOf_sound h hR h₄, listIn_sound h hR h₅,
        map_node, List.map_cons, List.map_append, List.map_nil, filledLeft, filled, List.cons_append]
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
  | n + 1, .node v :: more, ps, hp => by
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

/-! ## The clicks -/

theorem clicked_filled (elements : List Ref) (ch : Host.Choice) : clicked (elements.map F.addr) ch = (clicked elements ch).map F.addr := by
  unfold clicked
  split
  · rw [List.zipIdx_map, List.find?_map, Option.map_map, Option.map_map]; rfl
  · rfl

/-- No other element can be clicked. -/
theorem clicked_none {elements : List Ref} {ch : Host.Choice} (hc : ch ∉ allClicks elements) : clicked elements ch = none := by
  unfold clicked
  split
  · next target =>
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    rintro ⟨o, n⟩ hm ht
    exact hc (List.mem_map.2 ⟨(o, n), hm, congrArg (fun s => Host.Choice.userEvent (.click s)) (of_decide_eq_true ht)⟩)
  · rfl

theorem isQuiet_eq {O : Outside → Outside → Prop} {s t : Web.State M} (hh : PageFilled F O s t) : isQuiet t = isQuiet s := by
  unfold isQuiet
  rw [hh.tasks, hh.microtasks, hh.parallel, hh.registered, hh.turn, List.isEmpty_map, List.isEmpty_map, List.isEmpty_map]

theorem theDocument_eq {O : Outside → Outside → Prop} {s t : Web.State M} (hh : PageFilled F O s t) : theDocument t = (theDocument s).map F.addr := by
  unfold theDocument
  rw [hh.documents, List.head?_map]

/-- The visitor can click the same elements in both runs. -/
theorem theElementThatIsClicked_alike (nb : F.both = false) (h : Fills M F R) (hR : R σ τ) {HR : Web.State M → Web.State M → Prop} {O : Outside → Outside → Prop} {s t : Web.State M}
    (hh : PageFilled F O s t) (hn : HR s t) (k k' : Nat) : AnswersAlike Eq F R HR (theElementThatIsClicked k σ s) (theElementThatIsClicked k' τ t) := by
  unfold theElementThatIsClicked
  rw [isQuiet_eq hh, theDocument_eq hh]
  split
  · next ps hq hp =>
    obtain ⟨d, hd, hp⟩ := Option.bind_eq_some_iff.1 hp
    rw [hq, hd]
    simp only [Option.map_some, Option.bind_some, written_sound h hR hp]
    refine .choose fun ch x hx => ?_
    subst hx
    rw [elementsOf_filled, clicked_filled]
    cases clicked (elementsOf ps) ch with
    | none => exact .inl ⟨rfl, rfl⟩
    | some o => exact .inr ⟨.obj o, σ, τ, s, t, rfl, rfl, hR, hn⟩
  · exact .stop
  · exact .stop

/-! ## What is logged -/

/-- What was logged, as a ledger. -/
def ledgerOf (o : Outside) (current : Host.CauseId := 0) : Host.Ledger := { causes := {}, current, effects := o.effects, errors := o.errors }

/-- Nothing comes to this page from outside but clicks. -/
structure Alone (o : Outside) : Prop where
  events : o.events = []
  server : o.server = []
  page : o.page = {}

/-- The page has logged `es`, and then what the run with unknowns has. -/
structure Follows (es : List Entry) (k k' : Nat) (o p : Outside) : Prop where
  logged : ∃ fs, Logged (ledgerOf o) k fs ∧ Logged (ledgerOf p) k' (es ++ fs)
  one : Alone o
  two : Alone p

theorem follows (es : List Entry) : Outsides (Follows es) where
  lasts j h := { h with logged := let ⟨fs, h₁, h₂⟩ := h.logged; ⟨fs, h₁.later (Nat.le_succ _), h₂.later (by omega)⟩ }
  happening h _ := by rw [h.two.events, h.one.events]
  spend _ h :=
    { logged := h.logged, one := { h.one with events := by simp only [h.one.events]; rfl }, two := { h.two with events := by simp only [h.two.events]; rfl } }
  server h := h.two.server.trans h.one.server.symm
  page h := h.two.page.trans h.one.page.symm
  logged {_ _ o p} e c h :=
    { one := ⟨h.one.events, h.one.server, h.one.page⟩, two := ⟨h.two.events, h.two.server, h.two.page⟩
      logged := by
        obtain ⟨fs, h₁, h₂⟩ := h.logged
        have h₁ := (h₁.of_entries (l' := ledgerOf o c) rfl rfl).log e
        have h₂ := (h₂.of_entries (l' := ledgerOf p c) rfl rfl).log e
        rw [List.append_assoc] at h₂
        exact ⟨_, h₁.of_entries rfl rfl, h₂.of_entries rfl rfl⟩ }
  reported {_ _ o p} kind name message c h :=
    { one := ⟨h.one.events, h.one.server, h.one.page⟩, two := ⟨h.two.events, h.two.server, h.two.page⟩
      logged := by
        obtain ⟨fs, h₁, h₂⟩ := h.logged
        have h₁ := (h₁.of_entries (l' := ledgerOf o c) rfl rfl).report kind name message
        have h₂ := (h₂.of_entries (l' := ledgerOf p c) rfl rfl).report kind name message
        rw [List.append_assoc] at h₂
        exact ⟨_, h₁.of_entries rfl rfl, h₂.of_entries rfl rfl⟩ }

/-! ## The host -/

/-- An answer that asks for nothing. -/
def withoutChoice {State Choice : Type} (alg : AlgId) : HostAnswer M State Choice → HostAnswer M State Choice
  | .choose _ => .stop (.unsupported alg)
  | answer => answer

theorem withoutChoice_alike {State State' Choice Choice' : Type} {to : Choice' → Choice → Prop} {HR : State → State' → Prop} {x : HostAnswer M State Choice}
    {y : HostAnswer M State' Choice'} (nb : F.both = false) (alg : AlgId) (h : AnswersAlike to F R HR x y) : AnswersAlike to F R HR (withoutChoice alg x) y := by
  cases h with
  | choose => exact .stop
  | stop hy => exact .stop hy
  | value hR hh => exact .value hR hh
  | call hR hh => exact .call hR hh

variable (M) in
/-- The host of this page for a run with unknowns. Where it would have to ask for anything but a click, it is refused: for the time, or for a random number. -/
@[reducible] def unknownHost (S : Web.Bindings.Source) (K : Knowledge M.toSorts) (agent : Ref) : HostOps M where
  State := Web.State M
  Choice := Host.Choice
  op alg args step σ s := match Nat.beq alg n%"Dom.TheElementThatIsClicked" with
    | true => theElementThatIsClicked step σ s
    | false => withoutChoice alg (answerInside forget ((K.page M (K.bindings S agent)).op alg args step σ s))

theorem forget_under {O : (Ref → Option (LanguageValue M.toSorts)) → Nat → Nat → Outside → Outside → Prop} {agent agent' : Ref} {k k' : Nat} {s t : Web.State M}
    (hh : PageUnder agent agent' O F k k' s t) : PageUnder agent agent' O F k k' (forget s) (forget t) :=
  ⟨hh.agent, { hh.page with causes := rfl, current := rfl }⟩

/-- spec 025 FR2: the page's host does what the other one does, with values in the place of the unknowns, whatever it had logged before. Where the other one refuses
something, nothing is said of it. -/
theorem host_goes (nb : F.both = false) (h : Fills M F R) (hF : F.Knows K) (S : Web.Bindings.Source) (es : List Entry) (agent agent' : Ref) :
    HostGoes (unknownHost M S K agent) (hostOps M S agent') (fun _ _ => Eq) F R (PageUnder agent agent' (fun _ => Follows es) F) := by
  intro a args σ τ s t k k' hR hh
  cases ha : Nat.beq a n%"Dom.TheElementThatIsClicked" with
  | true =>
    simp only [unknownHost, hostOps, ha]
    exact theElementThatIsClicked_alike nb h hR hh.page (PageUnder.lasts (fun _ => follows es) 0 hh) (k + 1) (k' + 1)
  | false =>
    simp only [unknownHost, hostOps, ha]
    exact withoutChoice_alike nb a ((PageUnder.goes (fun _ => follows es) nb h hF S (more := Web.Bindings.bindings S agent') (assembly := fun _ _ => none) (fun hg => hg)
      (fun _ _ _ => rfl) k k' hR hh).inside forget_under)

/-- All that can happen where an operation waits. -/
def events (alg : AlgId) (σ : M.Store) (s : Web.State M) : List Host.Choice := match Nat.beq alg n%"Dom.TheElementThatIsClicked", (theDocument s).bind (written σ) with
  | true, some ps => allClicks (elementsOf ps)
  | _, _ => []

theorem no_other {S : Web.Bindings.Source} {agent : Ref} {a : AlgId} {args : List (Value M)} {k : Nat} {s : Web.State M}
    {f : Host.Choice → Option (Value M × M.Store × Web.State M)} (hf : (unknownHost M S K agent).op a args k σ s = .choose f) (ch : Host.Choice) (hc : ch ∉ events a σ s) :
    f ch = none := by
  cases ha : Nat.beq a n%"Dom.TheElementThatIsClicked" with
  | false =>
    simp only [unknownHost, ha] at hf
    unfold withoutChoice at hf
    split at hf
    · cases hf
    · next h => exact absurd hf (h f)
  | true =>
    simp only [unknownHost, ha, theElementThatIsClicked] at hf
    simp only [events, ha] at hc
    split at hf
    · next ps _ hp =>
      rw [hp] at hc
      cases hf
      simp only [clicked_none hc, Option.map_none]
    · cases hf
    · cases hf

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

/-! ## From one state to the next -/

/-- Whether WebAssembly was never used. -/
def isUnused (a : Web.Assembly M) : Bool :=
  let s := a.store
  decide (a.features = {}) && a.modules.isEmpty && a.types.isEmpty && a.hosts.isEmpty && a.runs.isEmpty && Nat.beq a.made 0 && a.blocks.isEmpty && a.lengths.isEmpty &&
    decide (a.failure = .trap) && s.tags.isEmpty && s.globals.isEmpty && s.mems.isEmpty && s.tables.isEmpty && s.funcs.isEmpty && s.datas.isEmpty && s.elems.isEmpty &&
    s.structs.isEmpty && s.arrays.isEmpty && s.exns.isEmpty && s.instances.isEmpty

theorem isUnused_spec {a : Web.Assembly M} (h : isUnused a = true) : a = {} := by
  obtain ⟨features, ⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, modules, types, hosts, runs, made, blocks, lengths, failure⟩ := a
  simp only [isUnused, Bool.and_eq_true, decide_eq_true_eq, Array.isEmpty_iff, List.isEmpty_iff, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

/-- Whether nothing comes to a page from outside but clicks. -/
def isAlone (s : Web.State M) : Bool := s.events.isEmpty && s.server.isEmpty && s.page.nodes.isEmpty && decide (s.page.url = u%"about:blank")

theorem isAlone_spec {s : Web.State M} (h : isAlone s = true) : Alone (outside s) := by
  simp only [isAlone, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  refine ⟨h₁, h₂, ?_⟩
  show s.page = {}
  revert h₃ h₄
  generalize s.page = p
  obtain ⟨url, nodes⟩ := p
  rintro rfl rfl; rfl

/-- Whether a host that has nothing to do keeps the same as another one, with its addresses elsewhere. -/
def isSame (T : Filling M.toSorts) (s t : Web.State M) : Bool :=
  isQuiet s && isQuiet t && decide (t.ledger.causes = s.ledger.causes) && decide (t.ledger.current = s.ledger.current) && decide (t.clock = s.clock) && decide (t.made = s.made) &&
    decide (t.returning = s.returning) && decide (t.resume = s.resume) && decide (t.documents = s.documents.map T.addr) && isUnused s.assembly && isUnused t.assembly

theorem isSame_sound {T : Filling M.toSorts} {s t : Web.State M} (h : isSame T s t = true) : PageFilled T (fun _ _ => True) s t := by
  simp only [isSame, isQuiet, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, ⟨⟨⟨⟨k₁, k₂⟩, k₃⟩, k₄⟩, k₅⟩⟩, hc⟩, hr⟩, hk⟩, hm⟩, hb⟩, he⟩, hd⟩, ha⟩, hz⟩ := h
  exact ⟨trivial, hc, hr, by rw [h₁, k₁]; rfl, by rw [h₂, k₂]; rfl, by rw [h₃, k₃]; rfl, hk, hm, by rw [h₅, k₅], hb, he, hd, by rw [h₄, k₄],
    by rw [isUnused_spec ha, isUnused_spec hz]; rfl⟩

/-- What was logged since a run with unknowns began. -/
def logOf (s : Web.State M) : List Entry := (timeline (Host.Observation.ofLedger s.ledger "" .completed)).map (·.2)

theorem logOf_eq {fs : List Entry} {k : Nat} {s : Web.State M} (h : Logged (ledgerOf (outside s)) k fs) : logOf s = fs := (h.of_entries (l' := s.ledger) rfl rfl).unique

theorem known_entries (u : Ref → Option (LanguageValue M.toSorts)) (es : List Entry) : (es.map Said.known).map (Said.entry u) = es := by
  rw [List.map_map]; exact List.map_id es

/-- Whether nothing was logged. -/
def isSilent (s : Web.State M) : Bool := s.ledger.effects.isEmpty && s.ledger.errors.isEmpty

theorem isSilent_spec {s : Web.State M} (h : isSilent s = true) (k : Nat) : Logged (ledgerOf (outside s)) k [] := by
  simp only [isSilent, Bool.and_eq_true, List.isEmpty_iff] at h
  exact Logged.nothing (l := ledgerOf (outside s)) h.1 h.2 k

section
variable {es : List Entry} {agent agent₀ agent' : Ref} {k k' : Nat} {s b t : Web.State M} {T G : Filling M.toSorts}

/-- What the page shows where it waits. -/
theorem shown_sound (h : Fills M F R) (hR : R σ τ) (hh : PageUnder agent agent' (fun _ => Follows es) F k k' s t) (hs : logOf s = []) {ps : List (Piece M.toSorts)} {bits : List Bit}
    (hp : (theDocument s).bind (written σ) = some ps) (hb : sightOf ps = some bits) :
    shown (Host.Observation.ofLedger t.ledger (seen τ (theDocument t)) .completed) = view es (textOf F.unknown bits) := by
  obtain ⟨fs, h₁, h₂⟩ := hh.page.outside.logged
  obtain rfl : fs = [] := (logOf_eq h₁).symm.trans hs
  rw [List.append_nil] at h₂
  rw [(h₂.of_entries (l' := t.ledger) rfl rfl).shown, theDocument_eq hh.page, seen_sound h hR hp hb]

/-- After an event the page is in the next state, and its log goes on. -/
theorem next_sound (hs : isSame T b s = true) (hq : isSilent b = true) (ha : isAlone b = true) (hT : T.addr agent₀ = agent)
    (hh : PageUnder agent agent' (fun _ => Follows es) G k k' s t) :
    PageUnder agent₀ agent' (fun _ => Follows (es ++ ((logOf s).map Said.known).map (Said.entry G.unknown))) (G.comp T) 0 k' b t := by
  obtain ⟨fs, h₁, h₂⟩ := hh.page.outside.logged
  refine ⟨(congrArg G.addr hT).trans hh.agent, (isSame_sound hs).comp hh.page ⟨⟨[], isSilent_spec hq 0, ?_⟩, isAlone_spec ha, hh.page.outside.two⟩⟩
  rw [known_entries, logOf_eq h₁, List.append_nil]
  exact h₂

theorem first_sound (hs : isSame T b t = true) (hq : isSilent b = true) (ha : isAlone b = true) (ha' : isAlone t = true) (hT : T.addr agent = agent')
    (hl : Logged t.ledger k es) : PageUnder agent agent' (fun _ => Follows es) T 0 k b t :=
  ⟨hT, { isSame_sound hs with
    outside := ⟨⟨[], isSilent_spec hq 0, by rw [List.append_nil]; exact hl.of_entries rfl rfl⟩, isAlone_spec ha, isAlone_spec ha'⟩ }⟩

end

end

/-! ## The page as a `Watch` -/

/-- spec 010 FR3: the page on lean-web's DOM only adds to its log. -/
theorem logs_only {p : EcmaEngine.Profile} (m : Dom.Made p) : LogsOnly (Dom.scriptRun m) fun s : Web.State (Page.M p) => s.ledger where
  shows hl := congrArg Shown.log (hl.shown _)
  each alg args k σ s s' hl := by
    change Host.Leads s' (match Nat.beq alg n%"Dom.TheElementThatIsClicked" with
      | true => Dom.theElementThatIsClicked k σ s
      | false => Facts.answerInside Dom.forget ((Web.environment (Page.M p) (Web.Bindings.bindings m.source _)).op alg args k σ s)) at hl
    split at hl
    · unfold Dom.theElementThatIsClicked at hl
      split at hl
      · obtain ⟨ch, v, σ', hl⟩ := hl
        obtain ⟨o, _, hl⟩ := Option.map_eq_some_iff.mp hl
        cases hl; exact .none rfl rfl
      · exact False.elim hl
      · exact False.elim hl
    · obtain ⟨t, ht, rfl⟩ := Facts.leads_inside hl
      exact (Web.logs_one _ _ alg args k σ s t ht).with_same rfl rfl

/-- spec 010 FR2: the page in the engine of a browser, which is made once. What one sees is its document, and the errors that nothing caught. -/
def watch (p : EcmaEngine.Profile) (hp : p ∈ Page.browsers) (m : Made p) (hm : m.program = program p) : Watch p where
  page := scriptRun m
  Kept := Web.State (Page.M p)
  Event := Host.Choice
  op K agent := (unknownHost (Page.M p) m.source K agent).op
  inside K agent n s := Knowledge.insidePage (M := Page.M p) K agent n s
  said s := (logOf s).map .known
  Beside es agent F := PageUnder (M := Page.M p) agent (agentOf p m.program) (fun _ => Follows es) F
  isEvent _ ch x := ch = x
  events a _ σ s := events (M := Page.M p) a σ s
  Sight := List Bit
  sight _ σ s := ((theDocument s).bind (written (M := Page.M p) σ)).bind sightOf
  text u bits := textOf (M := Page.M p) u bits
  fits T b w := isSame (M := Page.M p) T b w && isSilent b && isAlone b
  begins agent T b t k := match isSame (M := Page.M p) T b t && isSilent b && isAlone b && isAlone t && decide (T.addr agent = agentOf p m.program) with
    | true => logged? t.ledger k
    | false => none
  right := by
    have steps := has_steps p
    rw [← hm] at steps
    exact Summary.all_right steps (Click.has_room p hp) (Click.has_bits p hp)
  lasts es _ _ := PageUnder.lasts (M := Page.M p) fun _ => follows es
  agrees hA _ hi h := by
    simp only [Knowledge.insidePage, Bool.and_eq_true, Nat.blt_eq] at hi
    exact ⟨(hA.addr _ hi.1).symm.trans h.agent, h.page.agree hA hi.2⟩
  goes hF nb es agent := host_goes nb (Exact.fills p _ _) hF m.source es agent _
  total ch := ⟨ch, fun _ => rfl⟩
  no_other h := no_other (M := Page.M p) h
  shown _ := fun hR hh hs hx => by
    obtain ⟨ps, hp, hb⟩ := Option.bind_eq_some_iff.1 hx
    exact shown_sound (M := Page.M p) (Exact.fills p _ _) hR hh (List.map_eq_nil_iff.1 hs) hp hb
  fits_sound hf := fun hT hh => by
    simp only [Bool.and_eq_true] at hf
    exact next_sound (M := Page.M p) hf.1.1 hf.1.2 hf.2 hT hh
  begins_sound h := by
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact first_sound (M := Page.M p) hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2 (logged?_spec h)
    · cases h
  ledger t := t.ledger
  only := logs_only m
  logged h hs := by
    obtain ⟨fs, h₁, h₂⟩ := h.page.outside.logged
    obtain rfl : fs = [] := (logOf_eq h₁).symm.trans (List.map_eq_nil_iff.1 hs)
    rw [List.append_nil] at h₂
    exact h₂.of_entries rfl rfl

end Facts.Dom
