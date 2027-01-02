import Facts.Escape
import Facts.Pages.AnswerCheck

/-!
# What a page prints for a text, as a function of the text

A page gets one text from outside, and prints something. `Written` is what it prints, as a tree: whether the text is this or that one, and at its leaves pieces of a text, constant ones and the one from
outside. `Written.of` says it for a text, and knows of no machine and no store. `writes` reads the tree off the run with unknowns, and `writes_sound` is the theorem: for every text, the page comes to its
end, has written that to standard output, and has shown nothing else (spec 027 FR9).

So a page is a plain function, and something else, such as machine code, can be proved to compute the same one. A page that calls `JSON.parse` with the text has no such tree yet. So nothing is taken for
granted here, as it is in `Facts.Answers.same_for_every_answer`.
-/

namespace Facts.Writes

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json Facts.Answers ScriptRun

/-! ## Texts -/

/-- A piece of a text that is made of one from outside. -/
inductive Piece where
  /-- always this -/
  | always (s : String)
  /-- the text from outside -/
  | text
  /-- the same as HTML has it (`escapeText`) -/
  | escaped
deriving DecidableEq, Repr

/-- What it is for a text. -/
def Piece.of (t : String) : Piece → String
  | .always s => s
  | .text => t
  | .escaped => escapeText t

/-- Some pieces, one after the other. -/
def joined (t : String) : List Piece → String
  | [] => ""
  | q :: qs => q.of t ++ joined t qs

/-- One piece more in front. Two constant ones become one, so that the pieces are the same wherever a script cuts its texts. -/
def Piece.before : Piece → List Piece → List Piece
  | .always s, .always s' :: qs => .always (s ++ s') :: qs
  | .always s, qs => if s = "" then qs else .always s :: qs
  | q, qs => q :: qs

theorem joined_before (t : String) (q : Piece) (qs : List Piece) : joined t (q.before qs) = q.of t ++ joined t qs := by
  unfold Piece.before
  split
  · simp only [joined, Piece.of, String.append_assoc]
  · split
    · next e => subst e; simp [Piece.of]
    · rfl
  · rfl

def append : List Piece → List Piece → List Piece
  | [], rs => rs
  | q :: qs, rs => q.before (append qs rs)

theorem joined_append (t : String) : ∀ qs rs : List Piece, joined t (append qs rs) = joined t qs ++ joined t rs
  | [], rs => by simp [append, joined]
  | q :: qs, rs => by rw [append, joined_before, joined_append t qs rs, joined, String.append_assoc]

/-- What a page writes to standard output until it comes to its end. -/
inductive Written where
  /-- these pieces -/
  | text (ps : List Piece)
  /-- whether the text from outside is this one -/
  | is (s : String) (yes no : Written)
deriving DecidableEq, Repr

/-- What it writes for a text. -/
def Written.of (t : String) : Written → String
  | .text ps => joined t ps
  | .is s yes no => if t = s then yes.of t else no.of t

/-! ### Their code units -/

theorem units_append (s t : String) : Utf16.unitsOfString (s ++ t) = Utf16.unitsOfString s ++ Utf16.unitsOfString t := by
  unfold Utf16.unitsOfString; rw [String.toList_append, List.flatMap_append]

/-- The characters of the code units of a text are those of the text. -/
theorem characters_units : ∀ cs : List Char, Host.Test.characters (cs.flatMap fun c => Utf16.unitsOfCodePoint c.toNat) = cs
  | [] => rfl
  | c :: cs => by
    have ih := characters_units cs
    have valid : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := by
      rcases c.valid with h | h
      · exact .inl h
      · exact .inr h
    have back : Char.ofNat c.toNat = c := Char.ofNat_toNat c
    rw [List.flatMap_cons]
    generalize cs.flatMap (fun c => Utf16.unitsOfCodePoint c.toNat) = us at ih ⊢
    unfold Utf16.unitsOfCodePoint
    split
    · next low =>
      have no : (Nat.ble 0xD800 c.toNat && Nat.ble c.toNat 0xDFFF) = false := by
        rw [Bool.and_eq_false_iff]
        rcases valid with h | h
        · exact .inl (Bool.eq_false_iff.2 fun e => by have := Nat.ble_eq.mp e; omega)
        · exact .inr (Bool.eq_false_iff.2 fun e => by have := Nat.ble_eq.mp e; omega)
      cases us with
      | nil =>
        show Host.Test.characters [c.toNat] = _
        rw [Host.Test.characters, no, ite_eq_right Bool.false_ne_true, back, ← ih]; rfl
      | cons v us =>
        show Host.Test.characters (c.toNat :: v :: us) = _
        have no' : (Nat.ble 0xD800 c.toNat && Nat.ble c.toNat 0xDBFF && Nat.ble 0xDC00 v && Nat.ble v 0xDFFF) = false := by
          have : (Nat.ble 0xD800 c.toNat && Nat.ble c.toNat 0xDBFF) = false := by
            rw [Bool.and_eq_false_iff]
            rcases valid with h | h
            · exact .inl (Bool.eq_false_iff.2 fun e => by have := Nat.ble_eq.mp e; omega)
            · exact .inr (Bool.eq_false_iff.2 fun e => by have := Nat.ble_eq.mp e; omega)
          rw [this]; rfl
        rw [Host.Test.characters, no', ite_eq_right Bool.false_ne_true, no, ite_eq_right Bool.false_ne_true, back, ih]
    · next high =>
      have big : 0x10000 ≤ c.toNat ∧ c.toNat < 0x110000 := by omega
      show Host.Test.characters (((c.toNat - 0x10000) / 0x400 + 0xD800) :: ((c.toNat - 0x10000) % 0x400 + 0xDC00) :: us) = _
      have yes : (Nat.ble 0xD800 ((c.toNat - 0x10000) / 0x400 + 0xD800) && Nat.ble ((c.toNat - 0x10000) / 0x400 + 0xD800) 0xDBFF && Nat.ble 0xDC00 ((c.toNat - 0x10000) % 0x400 + 0xDC00) &&
          Nat.ble ((c.toNat - 0x10000) % 0x400 + 0xDC00) 0xDFFF) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq]; omega
      rw [Host.Test.characters, yes, ite_eq_left rfl, ih, show 0x10000 + ((c.toNat - 0x10000) / 0x400 + 0xD800 - 0xD800) * 0x400 + ((c.toNat - 0x10000) % 0x400 + 0xDC00 - 0xDC00) = c.toNat by omega, back]

/-- So two texts with the same code units are the same. -/
theorem units_inj {s t : String} (h : Utf16.unitsOfString s = Utf16.unitsOfString t) : s = t := by
  have := congrArg Host.Test.characters h
  unfold Utf16.unitsOfString at this
  rw [characters_units, characters_units] at this
  exact String.toList_inj.1 this

theorem fromUTF8_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  have valid : s.toUTF8.IsValidUTF8 := s.isValidUTF8
  rw [String.fromUTF8?, dite_eq_left valid]; rfl

/-! ## What a log has written -/

/-- What an entry writes to standard output, if it's a write of a text. -/
def ofEntry : Entry → Option String
  | .effect (.write .stdout bytes) => String.fromUTF8? bytes
  | _ => none

def ofLog : List Entry → Option String
  | [] => some ""
  | e :: es => match ofEntry e, ofLog es with
    | some s, some s' => some (s ++ s')
    | _, _ => none

/-- What a page has written to standard output, if it has shown nothing else. -/
def output (o : Shown) : Option String := ofLog o.log

/-! ## What the Symbols stand for -/

section
variable {p : EcmaEngine.Profile}

/-- A text as a String of the machine. -/
def str (p : EcmaEngine.Profile) (s : String) : Text := (Page.M p).strOfUnits (Utf16.unitsOfString s)

theorem units_str (s : String) : (Page.M p).strUnits (str p s) = Utf16.unitsOfString s := (Page.M p).laws.strUnits_of _ (source_units s)

theorem textOf_str (s : String) : Host.Test.textOf (M := Page.M p) (str p s) = s := by
  unfold Host.Test.textOf
  rw [units_str]
  unfold Utf16.unitsOfString
  rw [characters_units]
  exact String.ofList_toList

theorem str_of_units {s : Text} {t : String} (h : (Page.M p).strUnits s = Utf16.unitsOfString t) : s = str p t :=
  (Page.M p).laws.strUnits_inj _ _ (h.trans (units_str t).symm)

/-- The text that a String is, when it has no half of a surrogate pair. -/
def wholeText (p : EcmaEngine.Profile) (s : Text) : Option String :=
  let t := Host.Test.textOf (M := Page.M p) s
  match decide (Utf16.unitsOfString t = (Page.M p).strUnits s) with
  | true => some t
  | false => none

theorem wholeText_is {s : Text} {t : String} (h : wholeText p s = some t) : s = str p t := by
  unfold wholeText at h
  simp only at h
  split at h
  · next e => cases h; exact str_of_units (of_decide_eq_true e).symm
  · cases h

/-- Which texts some Symbols stand for. -/
abbrev Names := List (Nat × List Piece)

/-- The text that a value is, as far as that is known. -/
def piecesOf (p : EcmaEngine.Profile) (N : Names) : Val sorts → Option (List Piece)
  | .str s => (wholeText p s).map fun t => Piece.before (.always t) []
  | .sym r => N.lookup r
  | _ => none

/-- Each of them stands for its text, when this one comes from outside. -/
structure Names.Are (p : EcmaEngine.Profile) (N : Names) (t : String) (K : Knowledge sorts) (F : Filling sorts) : Prop where
  shape : ∀ r ps, N.lookup r = some ps → (K.shape r).isSome = true
  text : ∀ r ps, N.lookup r = some ps → F.val (.sym r) = .str (str p (joined t ps))

variable {P : Machine.Program} {N : Names} {t : String} {K K' : Knowledge sorts} {k : Nat} {a : Answers.Small} {F G : Filling sorts} {d : Config (Page.M p) (hostOps (Page.M p))}

theorem Names.Are.later (h : N.Are p t K F) (hl : Later K K' F G) : N.Are p t K' G where
  shape r ps hr := hl.shape r (h.shape r ps hr)
  text r ps hr := (hl.val r (h.shape r ps hr)).symm.trans (h.text r ps hr)

theorem piecesOf_is (h : N.Are p t K F) {v : Val sorts} {ps : List Piece} (hv : piecesOf p N v = some ps) : F.val v = .str (str p (joined t ps)) := by
  cases v with
  | str s =>
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hv
    rw [joined_before, joined, Piece.of, String.append_empty, ← wholeText_is hc]; rfl
  | sym r => exact h.text r ps hv
  | _ => cases hv

/-- Some values, one after the other. -/
def concatOf (p : EcmaEngine.Profile) (N : Names) : List (Val sorts) → Option (List Piece)
  | [] => some []
  | v :: vs => match piecesOf p N v, concatOf p N vs with
    | some ps, some qs => some (append ps qs)
    | _, _ => none

theorem concatOf_is (h : N.Are p t K F) : ∀ {vs : List (Val sorts)} {ps : List Piece}, concatOf p N vs = some ps →
    ∃ ss, strings (M := Page.M p) (vs.map F.val) = some ss ∧ EcmaEngine.StringCorrect.unitsOfAll (M := Page.M p) ss = Utf16.unitsOfString (joined t ps)
  | [], _, e => by cases e; exact ⟨[], rfl, rfl⟩
  | v :: vs, ps, e => by
    unfold concatOf at e
    split at e
    · next qs rs hq hr =>
      cases e
      obtain ⟨ss, hs, hu⟩ := concatOf_is h hr
      refine ⟨str p (joined t qs) :: ss, ?_, ?_⟩
      · show strings (M := Page.M p) (F.val v :: vs.map F.val) = _
        rw [piecesOf_is h hq]
        show (strings (M := Page.M p) (vs.map F.val)).map _ = _
        rw [hs]; rfl
      · rw [joined_append, units_append, ← hu, ← units_str (p := p)]; rfl
    · cases e

/-- With the text of a term, when it's made of these. -/
def Names.also (p : EcmaEngine.Profile) (N : Names) (T : Term sorts) : Names :=
  match decide (T.op = .concat) && !T.shape.isMarked, concatOf p N T.args with
  | true, some ps => (T.ref, ps) :: N
  | _, _ => N

theorem Names.Are.also (h : N.Are p t K F) {T : Term sorts} (later : Later K (Knowledge.also (M := Page.M p) K T) F (Filling.also (M := Page.M p) F T)) :
    (N.also p T).Are p t (Knowledge.also (M := Page.M p) K T) (Filling.also (M := Page.M p) F T) := by
  unfold Names.also
  split
  · next ps hT hps =>
    obtain ⟨op, marked⟩ := Bool.and_eq_true_iff.1 hT
    have op := of_decide_eq_true op
    have marked : T.shape.isMarked = false := by simpa using marked
    obtain ⟨ss, hs, hu⟩ := concatOf_is h hps
    have value : Term.value (M := Page.M p) F T = some ⟨.str (str p (joined t ps)), rfl⟩ := by
      have same : Prim.concatAll (M := Page.M p) 64 ss = str p (joined t ps) := str_of_units ((EcmaEngine.StringCorrect.concatAll_units 64 ss).trans hu)
      unfold Term.value
      rw [op]
      show ((strings (M := Page.M p) (T.args.map F.val)).map fun ss => Val.str (Prim.concatAll 64 ss)).bind Val.language? = _
      rw [hs, Option.map_some, same]; rfl
    have old := h.later later
    have cases_ (r : Nat) (qs : List Piece) (hr : ((T.ref, ps) :: N).lookup r = some qs) : (r = T.ref ∧ qs = ps) ∨ N.lookup r = some qs := by
      rw [List.lookup_cons] at hr
      split at hr
      · next e => cases hr; exact .inl ⟨LawfulBEq.eq_of_beq e, rfl⟩
      · exact .inr hr
    constructor
    · intro r qs hr
      rcases cases_ r qs hr with ⟨rfl, _⟩ | hr
      · show (if (T.ref : Nat) = T.ref ∧ T.shape.isMarked = false then some T.shape else K.shape T.ref).isSome = true
        rw [ite_eq_left ⟨rfl, marked⟩]; rfl
      · exact old.shape r qs hr
    · intro r qs hr
      rcases cases_ r qs hr with ⟨rfl, rfl⟩ | hr
      · refine Filling.val_sym_unknown _ (w := (⟨.str (str p (joined t qs)), rfl⟩ : Lang)) ?_
        exact (ite_eq_left ⟨rfl, marked⟩).trans value
      · exact old.text r qs hr
  · exact h.later later

/-! ## Questions -/

/-- A text that is always the same. -/
def alwaysOf : List Piece → Option String
  | [] => some ""
  | [.always s] => some s
  | _ => none

theorem alwaysOf_is {ps : List Piece} {s : String} (h : alwaysOf ps = some s) : joined t ps = s := by
  unfold alwaysOf at h
  split at h
  · cases h; rfl
  · cases h; simp [joined, Piece.of]
  · cases h

/-- Which text a question asks the one from outside about, and whether yes means that it's that one. -/
def questionOf (p : EcmaEngine.Profile) (N : Names) : Op → List (Val sorts) → Option (String × Bool)
  | .same .type, _ => none
  | .same _, [v, w] => match piecesOf p N v, piecesOf p N w with
    | some [.text], some qs => (alwaysOf qs).map (·, true)
    | some ps, some [.text] => (alwaysOf ps).map (·, true)
    | _, _ => none
  | .truth, [v] => match piecesOf p N v with
    | some [.text] => some ("", false)
    | _ => none
  | _, _ => none

theorem compared_strings {how : Sameness} (h : how ≠ .type) (s s' : String) : compared (M := Page.M p) how (.str (str p s)) (.str (str p s')) = decide (s = s') := by
  have same : (Page.M p).strIs (str p s) (str p s') = decide (s = s') :=
    Bool.eq_iff_iff.2 (((Page.M p).laws.strIs_iff _ _).trans ⟨fun e => decide_eq_true (units_inj ((units_str s).symm.trans (e.trans (units_str s')))), fun e => by rw [of_decide_eq_true e]⟩)
  cases how <;> first | exact absurd rfl h | exact same

/-- What the question says of the text from outside. -/
theorem questionOf_is (h : N.Are p t K F) {op : Op} {args : List (Val sorts)} {s : String} {y b : Bool} (hq : questionOf p N op args = some (s, y))
    (hb : Op.value (M := Page.M p) op (args.map F.val) = some (.bool b)) : b = (decide (t = s) == y) := by
  have whole : joined t [.text] = t := by simp [joined, Piece.of]
  unfold questionOf at hq
  split at hq
  · cases hq
  · next how v w no =>
    have value (x x' : String) (hv : F.val v = .str (str p x)) (hw : F.val w = .str (str p x')) : b = decide (x = x') := by
      have hb : (some (Val.bool (compared (M := Page.M p) how (F.val v) (F.val w))) : Option (Val sorts)) = some (.bool b) := hb
      rw [hv, hw] at hb
      exact (Val.bool.inj (Option.some.inj hb)).symm.trans (compared_strings no x x')
    split at hq
    · next qs hv hw =>
      obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.1 hq
      cases e
      rw [value _ _ (piecesOf_is h hv) (piecesOf_is h hw), whole, alwaysOf_is hc, beq_true]
    · next ps _ hv hw =>
      obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.1 hq
      cases e
      rw [value _ _ (piecesOf_is h hv) (piecesOf_is h hw), whole, alwaysOf_is hc, beq_true]
      exact decide_eq_decide.2 eq_comm
    · cases hq
  · next v =>
    split at hq
    · next hv =>
      cases hq
      have hb : Op.value (M := Page.M p) .truth [F.val v] = some (.bool b) := hb
      rw [piecesOf_is h hv, whole] at hb
      have hb : (some (Val.bool (!((Page.M p).strUnits (str p t)).isEmpty)) : Option (Val sorts)) = some (.bool b) := hb
      cases hb
      rw [units_str, _root_.beq_false]
      refine congrArg (!·) (Bool.eq_iff_iff.2 ?_)
      rw [List.isEmpty_iff, decide_eq_true_eq]
      exact ⟨fun e => units_inj (e.trans rfl), fun e => by rw [e]; rfl⟩
    · cases hq
  · cases hq

/-! ## What is logged -/

/-- What a log has written. -/
def textOfLog (p : EcmaEngine.Profile) (N : Names) : List (Said sorts) → Option (List Piece)
  | [] => some []
  | .known e :: es => match ofEntry e, textOfLog p N es with
    | some s, some qs => some (Piece.before (.always s) qs)
    | _, _ => none
  | .printed v :: es => match piecesOf p N v, textOfLog p N es with
    | some ps, some qs => some (append ps (Piece.before (.always "\n") qs))
    | _, _ => none

theorem textOfLog_is (h : N.Are p t K F) : ∀ {es : List (Said sorts)} {ps : List Piece}, textOfLog p N es = some ps →
    ofLog (es.map (Said.entry (M := Page.M p) F.unknown)) = some (joined t ps)
  | [], _, e => by cases e; rfl
  | .known e :: es, ps, he => by
    unfold textOfLog at he
    split at he
    · next s qs hs hq =>
      cases he
      show ofLog (e :: es.map (Said.entry (M := Page.M p) F.unknown)) = _
      rw [ofLog, textOfLog_is h hq, hs, joined_before]; rfl
    · cases he
  | .printed v :: es, ps, he => by
    unfold textOfLog at he
    split at he
    · next qs rs hq hr =>
      cases he
      have says : ofEntry (Said.entry (M := Page.M p) F.unknown (.printed v)) = some (joined t qs ++ "\n") := by
        have under : textUnder (M := Page.M p) F.unknown v = str p (joined t qs) := by
          have hv := piecesOf_is h hq
          cases v with
          | str s => exact Val.str.inj hv
          | sym r => exact (textUnder_sym (M := Page.M p) F r).trans (congrArg (textOr (M := Page.M p)) hv)
          | _ => cases hq
        show ofEntry (.effect (line (M := Page.M p) _)) = _
        rw [under]
        show String.fromUTF8? (Host.Test.textOf (M := Page.M p) (str p (joined t qs)) ++ "\n").toUTF8 = _
        rw [textOf_str, fromUTF8_toUTF8]
      show ofLog (Said.entry (M := Page.M p) F.unknown (.printed v) :: es.map (Said.entry (M := Page.M p) F.unknown)) = _
      rw [ofLog, says, textOfLog_is h hr, joined_append, joined_before, Piece.of, ← String.append_assoc]
    · cases he

/-! ## The check -/

/-- What is known of a case: what the page writes in it, or that it never comes. -/
inductive Case where
  | writes (w : Written)
  | never

/-- What a page writes from here on, when the plan is right. The Symbols of `N` stand for texts, and the numbers from `k` on are free. -/
def writesFrom (P : Machine.Program) (budget : Nat) : Plan → Names → Knowledge sorts → Nat → Answers.Small → Option Case
  | .ends, N, K, k, a => match runs (p := p) P budget K k a with
    | some (.ends x) => (textOfLog p N (ofConf x).log).map fun ps => .writes (.text ps)
    | _ => none
  | .term T rest, N, K, k, a => match T.fits (M := Page.M p) K && Nat.beq T.ref k && Nat.ble a.store.size k with
    | true => writesFrom P budget rest (N.also p T) (Knowledge.also (M := Page.M p) K T) (k + 1) a
    | false => none
  | .go steps rest, N, K, k, a => match goes (p := p) P steps K k a with
    | some b => match b.whole (p := p) K a.store with
      | true => writesFrom P budget rest N K k b
      | false => none
    | none => none
  | .never vs why, _, K, _, _ => match Knowledge.proves (M := Page.M p) K [] vs why ⟨-1, []⟩ with
    | true => some .never
    | false => none
  | .ask op args yes no, N, K, k, a => match (Knowledge.shapesOf (M := Page.M p) K args).any op.asks,
      writesFrom P budget yes N (Knowledge.assume (M := Page.M p) K op args true) k a, writesFrom P budget no N (Knowledge.assume (M := Page.M p) K op args false) k a with
    | true, some .never, some c => some c
    | true, some c, some .never => some c
    | true, some (.writes w), some (.writes w') => match questionOf p N op args with
      | some (s, true) => some (.writes (.is s w w'))
      | some (s, false) => some (.writes (.is s w' w))
      | none => none
    | _, _, _ => none
  | _, _, _, _, _ => none

/-- What a page writes that gets one text. -/
def writes (P : Machine.Program) (budget : Nat) (start : Option Answers.Small) : Plan → Option Case
  | .answer next => match start with
    | some a => match runs (p := p) P budget nothingYet firstUnknown a with
      | some (.waits x) =>
        let b := ofConf x
        match b.whole (p := p) nothingYet a.store && Nat.ble b.store.size firstUnknown, answered (p := p) P (withText p nothingYet b.store.size firstUnknown) firstUnknown b with
        | true, some a' => writesFrom (p := p) P budget next [(firstUnknown, [.text])] (withText p nothingYet b.store.size firstUnknown) (firstUnknown + 1) a'
        | _, _ => none
      | _ => none
    | none => none
  | _ => none

theorem writesFrom_sound (right : ∀ s ∈ (Summary.all : List (Summary (Page.M p))), s.Right P) {budget : Nat} {t : String} :
    ∀ (plan : Plan) {N : Names} {K : Knowledge sorts} {k : Nat} {a : Answers.Small} {F : Filling sorts} {d : Config (Page.M p) (hostOps (Page.M p))} {c : Case},
      writesFrom (p := p) P budget plan N K k a = some c → At (p := p) K k a F d → Whole p K a → N.Are p t K F →
      ∃ w, c = .writes w ∧ ∃ o, Talks (page p P) (isAnswer p) d [] [] o ∧ output o = some (w.of t)
  | .ends, N, K, k, a, F, d, c, hc, h, hw, is => by
    unfold writesFrom at hc
    split at hc
    case h_2 => cases hc
    next x hr =>
    obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.1 hc
    cases runs_sound right h hw hr with
    | ends hd hs hG hK hu =>
    refine ⟨_, rfl, _, .ends hd hs, ?_⟩
    rw [shows (P := P) (a := ofConf x) hu.host.logged]
    exact textOfLog_is (is.later (Later.moved (K := K) hG h.knows.unknown_ne)) hp
  | .term T rest, N, K, k, a, F, d, c, hc, h, hw, is => by
    unfold writesFrom at hc
    split at hc
    case h_2 => cases hc
    next ok =>
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨ht, hk⟩, size⟩ := ok
    obtain ⟨h', later⟩ := h.also hw ht (Nat.beq_eq.mp hk) (Nat.ble_eq.mp size)
    exact writesFrom_sound right rest hc h' (hw.less (also_less K T)) (is.also later)
  | .go steps rest, N, K, k, a, F, d, c, hc, h, hw, is => by
    unfold writesFrom at hc
    split at hc
    case h_2 => cases hc
    next b hr =>
    split at hc
    case h_2 => cases hc
    next hb =>
    obtain ⟨d', G, comes, here, whole, later⟩ := goes_sound right h hw hr hb
    obtain ⟨w, rfl, o, talks, ho⟩ := writesFrom_sound right rest hc here whole (is.later later)
    exact ⟨w, rfl, o, Talks.before (S := page p P) comes talks, ho⟩
  | .never vs why, N, K, k, a, F, d, c, hc, h, hw, is => by
    unfold writesFrom at hc
    split at hc
    case h_2 => cases hc
    next hp =>
    have no : 0 ≤ (-1 : Int) + 0 := proves_sound (M := Page.M p) h.knows (facts := []) (fun _ hm => absurd hm List.not_mem_nil) hp
    omega
  | .ask op args yes no, N, K, k, a, F, d, c, hc, h, hw, is => by
    unfold writesFrom at hc
    -- Each case is right when it comes, and one of them comes.
    have is' (b : Bool) : N.Are p t (Knowledge.assume (M := Page.M p) K op args b) F := is.later ⟨(assume_less (p := p) K op args b).shape, fun _ _ => rfl, fun _ hr => ⟨hr, rfl⟩⟩
    have all (b : Bool) := hw.less (assume_less (p := p) K op args b)
    have sayYes {c' : Case} (hc' : writesFrom (p := p) P budget yes N (Knowledge.assume (M := Page.M p) K op args true) k a = some c')
        (h' : At (p := p) (Knowledge.assume (M := Page.M p) K op args true) k a F d) := writesFrom_sound right yes hc' h' (all true) (is' true)
    have sayNo {c' : Case} (hc' : writesFrom (p := p) P budget no N (Knowledge.assume (M := Page.M p) K op args false) k a = some c')
        (h' : At (p := p) (Knowledge.assume (M := Page.M p) K op args false) k a F d) := writesFrom_sound right no hc' h' (all false) (is' false)
    have asked (ok : (Knowledge.shapesOf (M := Page.M p) K args).any op.asks = true) :
        ∃ b, Op.value (M := Page.M p) op (args.map F.val) = some (.bool b) ∧ At (p := p) (Knowledge.assume (M := Page.M p) K op args b) k a F d := by
      cases hs : Knowledge.shapesOf (M := Page.M p) K args with
      | none => rw [hs] at ok; cases ok
      | some ss => rw [hs] at ok; exact h.answers hs ok
    split at hc
    · next ok hy hn =>
      cases hc
      obtain ⟨b, _, h'⟩ := asked ok
      cases b with
      | true => obtain ⟨_, e, _⟩ := sayYes hy h'; cases e
      | false => exact sayNo hn h'
    · next _ ok hy hn =>
      cases hc
      obtain ⟨b, _, h'⟩ := asked ok
      cases b with
      | true => exact sayYes hy h'
      | false => obtain ⟨_, e, _⟩ := sayNo hn h'; cases e
    · next w w' ok hy hn =>
      obtain ⟨b, hb, h'⟩ := asked ok
      have one : ∃ o, Talks (page p P) (isAnswer p) d [] [] o ∧ output o = some ((if b = true then w else w').of t) := by
        cases b with
        | true => obtain ⟨_, e, rest⟩ := sayYes hy h'; cases e; exact rest
        | false => obtain ⟨_, e, rest⟩ := sayNo hn h'; cases e; exact rest
      obtain ⟨o, talks, ho⟩ := one
      split at hc
      · next s hq =>
        cases hc
        have says := questionOf_is is hq hb
        refine ⟨_, rfl, o, talks, ho.trans (congrArg some ?_)⟩
        cases b with
        | true => exact (ite_eq_left (show t = s by simpa using says.symm)).symm
        | false => exact (ite_eq_right (show ¬ t = s by simpa using says.symm)).symm
      · next s hq =>
        cases hc
        have says := questionOf_is is hq hb
        refine ⟨_, rfl, o, talks, ho.trans (congrArg some ?_)⟩
        cases b with
        | true => exact (ite_eq_right (show ¬ t = s by simpa using says.symm)).symm
        | false => exact (ite_eq_left (show t = s by simpa using says.symm)).symm
      · cases hc
    · cases hc
  | .next _, _, _, _, _, _, _, _, hc, _, _, _ => by unfold writesFrom at hc; cases hc
  | .answer _, _, _, _, _, _, _, _, hc, _, _, _ => by unfold writesFrom at hc; cases hc
  | .look _, _, _, _, _, _, _, _, hc, _, _, _ => by unfold writesFrom at hc; cases hc
  | .loop .., _, _, _, _, _, _, _, hc, _, _, _ => by unfold writesFrom at hc; cases hc
  | .stays _, _, _, _, _, _, _, _, hc, _, _, _ => by unfold writesFrom at hc; cases hc
  | .parse .., _, _, _, _, _, _, _, hc, _, _, _ => by unfold writesFrom at hc; cases hc

/-! ## Whole pages -/

/-- A run that asks for nothing comes to its end. -/
theorem ends_of_talks {M : Model} {S : ScriptRun M} {allowed : S.H.Choice → Bool} {c : Config M S.H} {o : Shown} (h : Talks S allowed c [] [] o) :
    ∃ v d e, Comes S.P S.H c d ∧ step S.P S.H d = .done v e ∧ o = shown (S.observe e) := by
  cases h with
  | ends hd hs => exact ⟨_, _, _, hd, hs, rfl⟩

/-- A choice is the answer with this text, when that fits into the page. -/
theorem textOf_sends {t : String} (fits : (Utf16.unitsOfString t).length ≤ mostUnits (Page.M p)) : textOf? (Page.M p) (sends t) = some (Utf16.unitsOfString t) := by
  unfold sends textOf?
  simp only [fromUTF8_toUTF8]
  show (match Nat.ble (Utf16.unitsOfString t).length (mostUnits (Page.M p)) with | true => some (Utf16.unitsOfString t) | false => none) = _
  rw [Nat.ble_eq_true_of_le fits]

/-- spec 027 FR9: for every text, a page that gets one asks for it once, comes to its end with it, and has written then what the tree says. -/
theorem writes_sound (right : ∀ s ∈ (Summary.all : List (Summary (Page.M p))), s.Right P) {budget : Nat} {src : Source} {plan : Plan} {w : Written}
    (h : writes (p := p) P budget (startOf (p := p) P budget src) plan = some (.writes w)) {t : String} (fits : (Utf16.unitsOfString t).length ≤ mostUnits (Page.M p)) :
    ∃ v c, (∀ cs, Runs P (hostOps (Page.M p)) ((page p P).start src) (sends t :: cs) (.done v c cs)) ∧ output (shown ((page p P).observe c)) = some (w.of t) := by
  have ht := textOf_sends (p := p) fits
  unfold writes at h
  split at h
  case h_2 => cases h
  next next =>
  split at h
  case h_2 => cases h
  next a ha =>
  obtain ⟨d, hd, hs, hw, _⟩ := startOf_spec ha
  split at h
  case h_2 => cases h
  next x hr =>
  dsimp only at h
  split at h
  case h_2 => cases h
  next a' ok ha' =>
  simp only [Bool.and_eq_true] at ok
  obtain ⟨hwb, size⟩ := ok
  obtain ⟨hw', grown⟩ := whole_spec hw.store (.refl _) hwb
  have at₀ := (smallOf_at hs).1
  cases runs_sound right at₀ hw hr with
  | @waits _ _ _ G _ hd' hG hK hu hn =>
  have hb : At (p := p) nothingYet firstUnknown (ofConf x) G _ := .of_under hK at₀.closed (at₀.plain.moved hG grown) at₀.below at₀.above at₀.begins at₀.marks hu
  obtain ⟨G', hG', hu', _⟩ := hb.text hw' (Nat.ble_eq.mp size) _ (textOf_length ht)
  obtain ⟨f, d', hs', _, hf, at', hwa⟩ := hG'.waits ht hu' ha'
  have whole := (whole_spec hw'.store (more_less nothingYet (ofConf x).store.size firstUnknown [] [.string (mostUnits (Page.M p))]) hwa).1
  have is : Names.Are p [(firstUnknown, [.text])] t (withText p nothingYet (ofConf x).store.size firstUnknown) G' := by
    have only (r : Nat) (ps : List Piece) (hr : ([(firstUnknown, [.text])] : Names).lookup r = some ps) : r = firstUnknown ∧ ps = [.text] := by
      rw [List.lookup_cons] at hr
      split at hr
      · next e => cases hr; exact ⟨LawfulBEq.eq_of_beq e, rfl⟩
      · cases hr
    constructor
    · intro r ps hr
      obtain ⟨rfl, _⟩ := only r ps hr
      have first : atFrom firstUnknown [Shape.string (mostUnits (Page.M p))] firstUnknown = some (Shape.string (mostUnits (Page.M p))) := (atFrom_add firstUnknown _ 0).trans rfl
      have known : (withText p nothingYet (ofConf x).store.size firstUnknown).shape firstUnknown = some (Shape.string (mostUnits (Page.M p))) := congrArg (·.or (nothingYet.shape firstUnknown)) first
      rw [known]; rfl
    · intro r ps hr
      obtain ⟨rfl, rfl⟩ := only r ps hr
      rw [show joined t [.text] = t by simp [joined, Piece.of]]
      exact G'.val_sym_unknown hu'
  obtain ⟨_, e, o, talks, ho⟩ := writesFrom_sound right next h at' whole is
  cases e
  obtain ⟨v, _, e, hd'', hs'', rfl⟩ := ends_of_talks talks
  exact ⟨v, e, fun cs => hd.runs (hd'.runs (.choice (Step_of_needs hs' hf) (hd''.runs (.done hs'')))), ho⟩

/-- In the engine of each browser, for every text: the page asks for it once, comes to its end with it, has written what `f` says to standard output then, and has shown nothing else. -/
def Prints (src : Source) (f : String → String) : Prop :=
  ∀ p ∈ Page.browsers, ∀ t, (Utf16.unitsOfString t).length ≤ mostUnits (Page.M p) → ∃ v c,
    (∀ cs, Runs (page p).P (hostOps (Page.M p)) ((page p).start src) (sends t :: cs) (.done v c cs)) ∧ output (shown ((page p).observe c)) = some (f t)

/-- spec 027 FR9: what the check makes of a plan is what the page writes, for every text, in each engine. -/
theorem prints {budget : Nat} {src : Source} {plan : EcmaEngine.Profile → Plan} {w : Written}
    (h : ∀ p ∈ Page.browsers, writes (p := p) (program p).plain budget (startOf (p := p) (program p).plain budget src) (plan p) = some (.writes w)) : Prints src w.of := fun p hp _ ht =>
  writes_sound (Summary.all_right (has_steps p) (Click.has_room p hp) (Click.has_bits p hp)) (h p hp) ht

end

end Facts.Writes
