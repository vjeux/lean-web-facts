import Facts.Linear
import Facts.Pages.AnswerBehind
import Facts.Pages.AnswerMatch
import Facts.Pages.Talks

/-!
# What a page does with every answer, and whether two pages do the same

A `Plan` says how a page with unknown answers goes on: where an answer comes, where `JSON.parse` reads one, which questions are asked of it there, and which terms and
questions about Numbers and Strings there are. `check` runs the page once for each case, with unknowns. Whoever makes the plan is not trusted (`check_sound`, spec 027
FR6, FR8).

For two scripts the plan goes through the first one to its end, and then through the second one. That gets the same answers: the unknowns stand for the same texts, and
where it reads one that the first script has read, the value has the same form and the same unknowns in it. The check says yes when both ask for their answers at places
where they have shown the same, and show the same at their ends.
-/

namespace Facts.Answers

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json ScriptRun

/-! ## Plans -/

inductive Plan where
  /-- The page comes to its end. -/
  | ends
  /-- The first script comes to its end, and the second one begins. -/
  | next (rest : Plan)
  /-- The page asks for an answer, and gets one. -/
  | answer (next : Plan)
  /-- `JSON.parse` reads a text that nobody knows: there is one plan for the SyntaxError, and one for each form that is left after these questions. Where the text was
  read before, only one of the two can come. -/
  | parse (asked : List Json.Asked) (error : Plan) (each : List Plan)
  /-- There is a term for the value of an operation. -/
  | term (t : Term sorts) (rest : Plan)
  /-- It depends on the answer to a question about Numbers or Strings how it goes on. -/
  | ask (op : Op) (args : List (Val sorts)) (yes no : Plan)
  /-- The run goes on for so many steps first. Nobody knows there yet what the rest of the plan says, so the run is the one of whoever made the plan. -/
  | go (steps : Nat) (rest : Plan)
  /-- `exec` looks through a text that nobody knows for a character of a set, and it is known whether there is one. -/
  | look (rest : Plan)
  /-- This case never comes, since what is known in it of some values doesn't go together, or with what is so of the values that a loop has left (`Course.facts`). -/
  | never (vs : List (Val sorts)) (why : List (Nat × Why))
  /-- The run is at the beginning of a loop that goes round as often as it may. There is one plan for each of the states in which it can be behind the loop (`Loop.behind`). -/
  | loop (l : Loop) (rest : List Plan)
  /-- This case never comes, since the last round of a loop would go on to another one in it. It is the last loop that is over, or so many loops before. -/
  | stays (before : Nat)
deriving Inhabited

/-- What is remembered beside the run: of the answers, and of what the first script has shown. -/
structure Course where
  /-- the Symbols of the texts that were given as answers, the first one first -/
  texts : List Ref := []
  /-- how many of them the script that runs has got -/
  got : Nat := 0
  /-- what is known of the texts that were read, the last one first -/
  readings : List Reading := []
  /-- what the first script had logged where it asked for each answer -/
  seen : List (List (Said sorts)) := []
  /-- what it had logged at its end, when that has come: then the second one runs -/
  last : Option (List (Said sorts)) := none
  /-- what is so of the values that the loops have left -/
  facts : List (Linear sorts) := []
  /-- of each loop that is over what its rounds do, and the values with which the last one has left it. The last loop comes first -/
  loops : List (Round × List (Val sorts)) := []

/-- With what is known behind a loop. -/
def Course.behind (c : Course) (b : Behind) : Course := { c with facts := c.facts ++ b.facts, loops := (b.round, b.values) :: c.loops }

section
variable {p : EcmaEngine.Profile}

/-! ## The check -/

/-- Whether the plan has to say how the run gets on: at a call of ParseJSON, and where `exec` begins to look through an unknown text. -/
def wantsPlan (P : Machine.Program) {K : Knowledge sorts} (c : Config (Page.M p) (unknownHost (Page.M p) K)) : Bool := callsParse P c || startsToLook c

/-- Where the run with unknowns comes to: its end, an answer, or a place where the plan has to say how it gets on. After a call that has a summary what has changed is
looked at. -/
def runs (P : Machine.Program) (budget : Nat) (K : Knowledge sorts) (text : Ref) (a : Small) : Option (Halt (Config (Page.M p) (unknownHost (Page.M p) K))) :=
  Knowledge.stretch (M := Page.M p) K Summary.all P (wantsPlan P)
    (fun seen c => match withinFrom (answers := Intl.Zones.answers p) K (Knowledge.insideAnswers (M := Page.M p) K) seen c with | true => some c.store | false => none) budget a.store (a.conf K text)

/-- Whether an entry of the log is an error that nobody caught. -/
def isError : Said sorts → Bool
  | .known e => e.error?.isSome
  | .printed _ => false

/-- Whether nothing in the log is one. -/
def Small.isQuiet (a : Small) : Bool := !a.log.any isError

/-- What is known when the next answer comes: its text is an unknown String. -/
def withText (p : EcmaEngine.Profile) (K : Knowledge sorts) (n k : Nat) : Knowledge sorts := K.more n k [] [.string (mostUnits (Page.M p))]

/-- Whether only unknowns are in a log of which something is known, so that it says the same later on. -/
def lasting (p : EcmaEngine.Profile) (K : Knowledge sorts) (log : List (Said sorts)) : Bool := log.all (K.withinSaid (M := Page.M p) 0)

/-- The run after an answer, which is the text that the Symbol stands for. -/
def answered (P : Machine.Program) (K : Knowledge sorts) (text : Ref) (b : Small) : Option Small :=
  match Knowledge.step (M := Page.M p) K P (unknownHost (Page.M p) K) (b.conf K text) with
  | .needs _ g => match g true, g false with
    | some c, none => match (ofConf c).whole (p := p) K b.store with
      | true => some (ofConf c)
      | false => none
    | _, _ => none
  | _ => none

/-- What was known of a text. -/
def Course.before (c : Course) (text : Ref) : Option Reading := c.readings.find? fun r => Nat.beq r.text text

/-- The form that its value has, as far as that is known, or `none` when the text is no JSON. -/
def formOf : Option Reading → Option Answer
  | some r => r.form
  | none => some .any

/-- Whether the text can be no JSON. -/
def mayFail : Option Reading → Bool
  | some r => r.form.isNone
  | none => true

/-- Whether both are so, asked at the same time. -/
def bothAtOnce (f g : Unit → Bool) : Bool :=
  let second := Task.spawn g
  f () && second.get

theorem bothAtOnce_eq (f g : Unit → Bool) : bothAtOnce f g = (f () && g ()) := rfl

mutual
/-- Whether the plan is one for the page from here on. Without a second script no case of it may come to an error that nobody catches, and with one both have to show the
same. The numbers from `k` on are free for unknowns, and no cell may get one. -/
def check (P : Machine.Program) (budget : Nat) (second : Option Small) : Plan → Course → Knowledge sorts → Nat → Small → Bool
  | .ends, c, K, k, a => match runs (p := p) P budget K k a with
    | some (.ends x) => match c.last with
      | some last => Nat.beq c.got c.texts.length && decide ((ofConf x).log = last)
      | none => second.isNone && (ofConf x).isQuiet
    | _ => false
  | .next rest, c, K, k, a => match runs (p := p) P budget K k a with
    | some (.ends x) => match c.last, second with
      | none, some a₂ => (ofConf x).whole (p := p) K a.store && lasting p K (ofConf x).log && check P budget second rest { c with got := 0, last := some (ofConf x).log } (ofUnknowns K) k a₂
      | _, _ => false
    | _ => false
  | .answer next, c, K, k, a => match runs (p := p) P budget K k a with
    | some (.waits x) =>
      let b := ofConf x
      b.whole (p := p) K a.store && Nat.ble b.store.size k && match c.last with
      | none => (second.isSome || b.isQuiet) && lasting p K b.log && match answered (p := p) P (withText p K b.store.size k) k b with
        | some a' => check P budget second next { c with texts := c.texts ++ [k], got := c.got + 1, seen := c.seen ++ [b.log] } (withText p K b.store.size k) (k + 1) a'
        | none => false
      | some _ => match c.texts[c.got]? with
        | some r => decide (c.seen[c.got]? = some b.log) && match answered (p := p) P K r b with
          | some a' => check P budget second next { c with got := c.got + 1 } K k a'
          | none => false
        | none => false
    | _ => false
  | .term t rest, c, K, k, a => t.fits (M := Page.M p) K && Nat.beq t.ref k && Nat.ble a.store.size k && check P budget second rest c (Knowledge.also (M := Page.M p) K t) (k + 1) a
  | .ask op args yes no, c, K, k, a => (match Knowledge.shapesOf (M := Page.M p) K args with | some ss => op.asks ss | none => false) &&
      bothAtOnce (fun _ => check P budget second yes c (Knowledge.assume (M := Page.M p) K op args true) k a) fun _ =>
        check P budget second no c (Knowledge.assume (M := Page.M p) K op args false) k a
  | .never vs why, c, K, _, _ => Knowledge.proves (M := Page.M p) K c.facts vs why ⟨-1, []⟩
  | .loop l rest, c, K, k, a => match l.behind p P a K k c.facts with
    | some bs => checkBehind P budget second rest c bs
    | none => false
  | .stays before, c, K, _, _ => match c.loops[before]? with
    | some (round, values) => staysIn p K values round
    | none => false
  | .go steps rest, c, K, k, a => match goes (p := p) P steps K k a with
    | some b => b.whole (p := p) K a.store && check P budget second rest c K k b
    | none => false
  | .look rest, c, K, k, a => match runs (p := p) P budget K k a with
    | some (.sees x) =>
      let b := ofConf x
      match lookOf p K b with
      | .ok l => b.whole (p := p) K a.store && Nat.ble b.store.size k && decide (K.marks b.store.size = .anything) && (l.after b).whole (p := p) (l.knows K k b) b.store &&
          check P budget second rest c (l.knows K k b) k (l.after b)
      | .error _ => false
    | _ => false
  | .parse asked error each, c, K, k, a => match runs (p := p) P budget K k a with
    | some (.sees x) =>
      let b := ofConf x
      let n := b.store.size
      match callOf p P K b with
      | some call =>
        let before := c.before call.text
        b.whole (p := p) K a.store && Nat.ble n k && decide (K.marks n = .anything) &&
        (!mayFail before || (
          let K₁ := K.more n k (errorCells call.error n) []
          let a₁ := call.after b (.throw (.obj n)) (errorCells call.error n)
          a₁.whole (p := p) K₁ b.store && check P budget second error { c with readings := { text := call.text, form := none } :: c.readings } K₁ k a₁)) &&
        match formOf before with
        | some f => checkEach P budget second each c K k call b (knownOf before) (formsFrom f asked)
        | none => true
      | none => false
    | _ => false
/-- The same for each state behind a loop. -/
def checkBehind (P : Machine.Program) (budget : Nat) (second : Option Small) : List Plan → Course → List Behind → Bool
  | [], _, bs => bs.isEmpty
  | plan :: plans, c, b :: bs => bothAtOnce (fun _ => check P budget second plan (c.behind b) b.known b.next b.state) fun _ => checkBehind P budget second plans c bs
  | _ :: _, _, [] => false
/-- The same for each form of an answer. -/
def checkEach (P : Machine.Program) (budget : Nat) (second : Option Small) : List Plan → Course → Knowledge sorts → Nat → Call → Small → Leaves → List Answer → Bool
  | [], _, _, _, _, _, _, fs => fs.isEmpty
  | plan :: plans, c, K, k, call, b, known, f :: fs =>
    let n := b.store.size
    let B := call.base known k f
    let s := Json.small B (n + 1) k f
    let K₁ := K.more n k (valueCells B n k f) s.shapes
    let a₁ := call.after b (.normal (.record n)) (valueCells B n k f)
    f.isPlain && a₁.whole (p := p) K₁ b.store && bothAtOnce (fun _ => check P budget second plan { c with readings := readAs call.text known k f :: c.readings } K₁ (k + s.shapes.length) a₁)
      fun _ => checkEach P budget second plans c K k call b known fs
  | _ :: _, _, _, _, _, _, _, [] => false
end

/-! ## What the check says -/

/-- The real host logs no error, if there is none here. -/
theorem quiet_log {u : Ref → Option Lang} {log : List (Said sorts)} (hq : log.any isError = false) : ∀ e ∈ log.map (Said.entry (M := Page.M p) u), e.error? = none := by
  intro e he
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
  cases s with
  | known e => exact Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 (Bool.eq_false_iff.2 (List.any_eq_false.1 hq _ hs)))
  | printed => rfl

/-- Whether a choice is an answer that fits into the page. -/
def isAnswer (p : EcmaEngine.Profile) (ch : Host.Choice) : Bool := (textOf? (Page.M p) ch).isSome

/-- What can be seen of a log, when the unknowns are these. -/
def seenOf (p : EcmaEngine.Profile) (F : Filling sorts) (log : List (Said sorts)) : Shown := view (log.map (Said.entry (M := Page.M p) F.unknown)) ""

variable {P : Machine.Program} {K K' : Knowledge sorts} {k : Nat} {a : Small} {F G : Filling sorts} {d : Config (Page.M p) (hostOps (Page.M p))}

/-- What can be seen where a run is, is in the log of the run with unknowns, with the values in their place. -/
theorem shows (h : Logged d.host.ledger d.steps (a.log.map (Said.entry (M := Page.M p) F.unknown))) : shown ((page p P).observe d) = seenOf p F a.log := h.shown ""

/-- A log in which only unknowns are of which something is known says the same as long as each of them stands for the same. -/
theorem seen_later {log : List (Said sorts)} (h : lasting p K log = true) (hl : Later K K' F G) : seenOf p F log = seenOf p G log := by
  unfold seenOf
  refine congrArg (view · "") (List.map_congr_left fun s hs => ?_)
  have hs := List.all_eq_true.1 h s hs
  cases s with
  | known => rfl
  | printed v => cases v with
    | sym r =>
      have hr : (K.shape r).isSome = true := by
        have hs : ((K.shape r).isSome || Nat.blt r 0) = true := hs
        rcases Bool.or_eq_true_iff.1 hs with h | h
        · exact h
        · exact absurd (Nat.blt_eq.mp h) (Nat.not_lt_zero _)
      have e : textUnder (M := Page.M p) F.unknown (.sym r) = textUnder (M := Page.M p) G.unknown (.sym r) :=
        (textUnder_sym (M := Page.M p) F r).trans ((congrArg (textOr (M := Page.M p)) (hl.val r hr)).trans (textUnder_sym (M := Page.M p) G r).symm)
      exact congrArg (fun s : Text => Entry.effect (line (M := Page.M p) s)) e
    | _ => rfl

theorem lasting_later {log : List (Said sorts)} (h : lasting p K log = true) (hK : K.Less K') : lasting p K' log = true :=
  List.all_eq_true.2 fun s hs => withinSaid_less (p := p) hK (List.all_eq_true.1 h s hs)

/-- Where the run with unknowns comes to, as it is known between two nodes of a plan. -/
theorem runs_sound (right : ∀ s ∈ (Summary.all : List (Summary (Page.M p))), s.Right P) (h : At (p := p) K k a F d) (hw : Whole p K a) {budget : Nat}
    {x : Halt (Config (Page.M p) (unknownHost (Page.M p) K))} (hr : runs (p := p) P budget K k a = some x) :
    Halts (answers := Intl.Zones.answers p) (H := unknownHost (Page.M p) K) (H' := hostOps (Page.M p)) P (HostUnder (M := Page.M p)) K (wantsPlan P) F d x :=
  stretch_sound (answers := Intl.Zones.answers p) (H := unknownHost (Page.M p) K) (H' := hostOps (Page.M p)) (HR := HostUnder (M := Page.M p))
    (host := Knowledge.insideAnswers (M := Page.M p) K) (to := fun F s _ => standsFor (M := Page.M p) F.unknown s) right (fun F _ _ _ _ j h => HostUnder.lasts (M := Page.M p) F j h)
    (fun hA _ hi h => HostUnder.agree (M := Page.M p) h hA hi) h.closed (fun F hF nb => host_goes (M := Page.M p) nb (Exact.fills p _ F) hF) hr hw.store h.knows h.plain.both (h.under k)

theorem goes_sound (right : ∀ s ∈ (Summary.all : List (Summary (Page.M p))), s.Right P) (h : At (p := p) K k a F d) (hw : Whole p K a) {steps : Nat} {b : Small}
    (hr : goes (p := p) P steps K k a = some b) (hb : b.whole (p := p) K a.store = true) :
    ∃ d' G, Comes P (hostOps (Page.M p)) d d' ∧ At (p := p) K k b G d' ∧ Whole p K b ∧ Later K K F G :=
  let ⟨d', G, comes, here, whole, later, _⟩ := goes_moved right h hw hr hb
  ⟨d', G, comes, here, whole, later⟩

/-! ### Answers -/

/-- The code units of a text are code units. -/
theorem source_units (t : String) : ∀ u ∈ Source.ofString t, u < 65536 := by
  intro u hu
  unfold Source.ofString Utf16.unitsOfString at hu
  simp only [List.mem_flatMap] at hu
  obtain ⟨c, _, hu⟩ := hu
  have valid : c.toNat < 0x110000 := by
    rcases c.valid with h | h
    · exact Nat.lt_trans h (by decide)
    · exact h.2
  unfold Utf16.unitsOfCodePoint at hu
  split at hu
  · next le => rw [List.mem_singleton.1 hu]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> omega

/-- The units of an answer are code units. -/
theorem textOf_lt {ch : Host.Choice} {t : List Nat} (h : textOf? (Page.M p) ch = some t) : ∀ u ∈ t, u < 65536 := by
  unfold textOf? at h
  split at h
  · split at h
    · split at h
      · cases h; exact source_units _
      · cases h
    · cases h
  · cases h

theorem textOf_length {ch : Host.Choice} {t : List Nat} (h : textOf? (Page.M p) ch = some t) : (Page.M p).strLength ((Page.M p).strOfUnits t) ≤ mostUnits (Page.M p) := by
  rw [(Page.M p).laws.strLength_eq, (Page.M p).laws.strUnits_of _ (textOf_lt h)]
  unfold textOf? at h
  split at h
  · split at h
    · split at h
      · next hl => cases h; exact Nat.ble_eq.mp hl
      · cases h
    · cases h
  · cases h

/-- The text of the next answer is an unknown String, whatever it is. -/
theorem At.text (h : At (p := p) K k a F d) (hw : Whole p K a) (size : a.store.size ≤ k) (t : List Nat) (ht : (Page.M p).strLength ((Page.M p).strOfUnits t) ≤ mostUnits (Page.M p)) :
    ∃ G, At (p := p) (withText p K a.store.size k) (k + 1) a G d ∧ G.unknown k = some ⟨.str ((Page.M p).strOfUnits t), rfl⟩ ∧ Later K (withText p K a.store.size k) F G := by
  let w : Lang := ⟨.str ((Page.M p).strOfUnits t), rfl⟩
  have fresh : Fresh F a.store.size d.store.size d.store.size [] :=
    { grows := Nat.le_refl _, old := fun r hr => h.store.addr_lt hr, new := fun _ h => absurd h List.not_mem_nil, apart := .nil, alone := h.plain.shared }
  have agree : Agree K a.store.size F (F.more fresh k [w] [] none) :=
    more_agree fresh h.plain (fun r hr => hr.elim (h.below r) fun hr => Nat.lt_of_lt_of_le hr size) (fun _ _ e => by cases e) h.knows.unknown_ne
  have knows := more_knows (p := p) (answers := Intl.Zones.answers p) (m := none) (us := [w]) (shapes := [.string (mostUnits (Page.M p))]) (cells := []) fresh h.plain h.knows h.closed h.below
    (fun _ _ e => by cases e) rfl fun i s u hs hu => by
      cases i with
      | zero => cases hs; cases hu; exact .string _ ht
      | succ i => cases hs
  have filled := more_filled (m := none) (us := [w]) (k := k) (cells := []) h.store (.refl _) hw.store fresh agree rfl fun _ _ h => by cases h
  refine ⟨F.more fresh k [w] [] none, h.agree hw agree knows.1 knows.2 (more_plain fresh h.plain) (fun r hr => more_below h.below r hr) (fun r hr => more_above h.above h.begins r hr)
    (Nat.le_succ_of_le h.begins) h.marks filled, ?_, .of_agree (more_less K _ _ _ _) agree⟩
  show (atFrom k [w] k).or _ = _
  rw [show atFrom k [w] k = some w from (atFrom_add k [w] 0).trans rfl]; rfl

/-- A page that waits for an answer: it takes nothing else, and with one it goes on like the run with unknowns where a Symbol stands for that text. -/
theorem At.waits {text : Ref} {b : Small} {t : List Nat} {ch : Host.Choice} (h : At (p := p) K k a F d) (ht : textOf? (Page.M p) ch = some t)
    (is : F.unknown text = some ⟨.str ((Page.M p).strOfUnits t), rfl⟩) (ha : answered (p := p) P K text a = some b) :
    ∃ f d', step P (hostOps (Page.M p)) d = .needs d f ∧ (∀ ch, isAnswer p ch = false → f ch = none) ∧ f ch = some d' ∧ At (p := p) K k b F d' ∧ b.whole (p := p) K a.store = true := by
  unfold answered at ha
  split at ha
  case h_2 => cases ha
  next x g hs =>
  split at ha
  case h_2 => cases ha
  next c hc hno =>
  split at ha
  case h_2 => cases ha
  next hw =>
  cases ha
  have goes : HostGoes (unknownHost (Page.M p) K) (hostOps (Page.M p)) (fun s _ => standsFor (M := Page.M p) F.unknown s) F (Filled F) (HostUnder (M := Page.M p) F) :=
    host_goes (M := Page.M p) h.plain.both (Exact.fills p _ F) h.knows
  obtain ⟨f, hf, all⟩ := waits_under (answers := Intl.Zones.answers p) (H := unknownHost (Page.M p) K) (H' := hostOps (Page.M p)) (F := F)
    (to := fun F s _ => standsFor (M := Page.M p) F.unknown s) (HR := HostUnder (M := Page.M p)) h.knows h.plain.both goes (fun j h => HostUnder.lasts (M := Page.M p) F j h) hs (h.under text)
  rcases all ch true (by unfold standsFor; rw [ht]; exact ⟨rfl, is⟩) with ⟨e, _⟩ | ⟨c₂, d', e, e', hu⟩
  · rw [hc] at e; cases e
  rw [hc] at e; cases e
  refine ⟨f, d', hf, fun ch hn => ?_, e', .of_under h.knows h.closed ?_ h.below h.above h.begins h.marks hu, hw⟩
  · have hn : textOf? (Page.M p) ch = none := Option.isSome_eq_false_iff.1 hn |> Option.isNone_iff_eq_none.1
    rcases all ch false (by unfold standsFor; rw [hn]) with ⟨_, e⟩ | ⟨_, _, e, _⟩
    · exact e
    · rw [hno] at e; cases e
  · have grown : a.store.size ≤ c.store.size := by
      simp only [Small.whole, Bool.and_eq_true] at hw
      exact withinSince_size hw.1.1.1.1.1
    exact h.plain.moved (.refl F) grown

/-! ### Both scripts -/

/-- What the two scripts did so far with some answers. The first one showed `seen` where it asked for each of them, and `last` at its end. -/
structure Course.Is (p : EcmaEngine.Profile) (read : Text → Option Json.Value) (ans : Nat → Host.Choice) (c : Course) (K : Knowledge sorts) (F : Filling sorts) : Prop where
  texts : ∀ i r, c.texts[i]? = some r → (K.shape r).isSome = true ∧ ∃ t, textOf? (Page.M p) (ans i) = some t ∧ F.val (.sym r) = .str ((Page.M p).strOfUnits t)
  readings : ∀ r ∈ c.readings, r.Is read K F
  seen : ∀ log ∈ c.seen, lasting p K log = true
  last : ∀ log, c.last = some log → lasting p K log = true
  size : c.seen.length = c.texts.length
  /-- While the first script runs it has got them all. -/
  first : c.last = none → c.got = c.texts.length
  got : c.got ≤ c.texts.length
  facts : ∀ f ∈ c.facts, sumKnown p K f = true ∧ 0 ≤ Linear.value (M := Page.M p) F f
  /-- Each of these rounds has left its loop with these values. -/
  loops : ∀ r ∈ c.loops, (∀ v ∈ r.2, Knowledge.settled (M := Page.M p) K v = true) ∧ ∃ ws, Round.goes (M := Page.M p) r.1 (r.2.map F.val) = some (.left ws)

theorem Course.Is.later {read : Text → Option Json.Value} {ans : Nat → Host.Choice} {c : Course} (h : c.Is p read ans K F) (hl : Later K K' F G) (hK : K.Less K') : c.Is p read ans K' G where
  texts i r hr := by obtain ⟨hs, t, ht, hv⟩ := h.texts i r hr; exact ⟨hl.shape r hs, t, ht, (hl.val r hs).symm.trans hv⟩
  readings r hr := (h.readings r hr).later hl
  seen log hm := lasting_later (h.seen log hm) hK
  last log hm := lasting_later (h.last log hm) hK
  size := h.size
  first := h.first
  got := h.got
  facts f hf := by
    obtain ⟨known, holds⟩ := h.facts f hf
    exact ⟨List.all_eq_true.2 fun t ht => (hl.known (p := p) (List.all_eq_true.1 known t ht)).1, by
      rw [← value_same (p := p) known fun v hv => (hl.known (p := p) hv).2]; exact holds⟩
  loops r hr := by
    obtain ⟨known, ws, goes⟩ := h.loops r hr
    have e : r.2.map F.val = r.2.map G.val := List.map_congr_left fun v hv => (hl.known (p := p) (known v hv)).2
    exact ⟨fun v hv => (hl.known (p := p) (known v hv)).1, ws, (congrArg (Round.goes (M := Page.M p) r.1) e).symm.trans goes⟩

/-- Behind a loop more is so: what the loop has left. -/
theorem Course.Is.behind {read : Text → Option Json.Value} {ans : Nat → Host.Choice} {c : Course} (h : c.Is p read ans K F) {b : Behind} {d : Config (Page.M p) (hostOps (Page.M p))} (hb : IsBehind p K F b G d) :
    (c.behind b).Is p read ans b.known G :=
  let h := h.later hb.later hb.less
  { texts := h.texts
    readings := h.readings
    seen := h.seen
    last := h.last
    size := h.size
    first := h.first
    got := h.got
    facts := fun f hf => (List.mem_append.1 hf).elim (h.facts f) (hb.facts f)
    loops := fun r hr => (List.mem_cons.1 hr).elim (fun e => by subst e; exact ⟨hb.settled, hb.leaves⟩) (h.loops r) }

theorem before_is {read : Text → Option Json.Value} {ans : Nat → Host.Choice} {c : Course} (h : c.Is p read ans K F) {text : Ref} (r : Reading) (hr : c.before text = some r) :
    r.text = text ∧ r.Is read K F := ⟨Nat.eq_of_beq_eq_true (by simpa using List.find?_some hr), h.readings r (List.mem_of_find?_eq_some hr)⟩

/-- What is said of the runs from a place on, for these answers, when the texts that the first script gets are `n` in all.

While the first script runs: from here it gets those that it hasn't got yet, and shows `seen` and then `o`. Without a second script nothing of that is an error. With one,
that one shows the same from its beginning, for all of these answers.

While the second one runs: it gets the others, and shows from here on what the first one has shown. -/
def Says (p : EcmaEngine.Profile) (P : Machine.Program) (d₂ : Option (Config (Page.M p) (hostOps (Page.M p)))) (ans : Nat → Host.Choice) (c : Course) (F : Filling sorts)
    (d : Config (Page.M p) (hostOps (Page.M p))) : Prop :=
  match c.last with
  | some last => Talks (page p P) (isAnswer p) d (giving ans c.got (c.texts.length - c.got)) ((c.seen.drop c.got).map (seenOf p F)) (seenOf p F last)
  | none => ∃ n seen o, Talks (page p P) (isAnswer p) d (giving ans c.got n) seen o ∧ match d₂ with
    | none => ∀ s ∈ o :: seen, ∀ e ∈ s.log, e.error? = none
    | some d₂ => Talks (page p P) (isAnswer p) d₂ (giving ans 0 (c.got + n)) (c.seen.map (seenOf p F) ++ seen) o

/-- What was known where the run was stays so where it has come to. -/
theorem Says.before {d₂ : Option (Config (Page.M p) (hostOps (Page.M p)))} {ans : Nat → Host.Choice} {read : Text → Option Json.Value} {c : Course}
    {d' : Config (Page.M p) (hostOps (Page.M p))} (hc : Comes P (hostOps (Page.M p)) d d') (is : c.Is p read ans K F) (hl : Later K K' F G) (h : Says p P d₂ ans c G d') :
    Says p P d₂ ans c F d := by
  have seen : c.seen.map (seenOf p G) = c.seen.map (seenOf p F) := List.map_congr_left fun log hm => (seen_later (is.seen log hm) hl).symm
  unfold Says at h ⊢
  cases hl' : c.last with
  | some last =>
    rw [hl'] at h
    have h : Talks (page p P) (isAnswer p) d' (giving ans c.got (c.texts.length - c.got)) ((c.seen.drop c.got).map (seenOf p G)) (seenOf p G last) := h
    have drop : (c.seen.drop c.got).map (seenOf p G) = (c.seen.drop c.got).map (seenOf p F) := by rw [List.map_drop, seen, ← List.map_drop]
    rw [drop, ← seen_later (is.last last hl') hl] at h
    exact Talks.before (S := page p P) hc h
  | none =>
    rw [hl'] at h
    obtain ⟨n, seen', o, ht, h⟩ := h
    refine ⟨n, seen', o, Talks.before (S := page p P) hc ht, ?_⟩
    cases d₂ with
    | none => exact h
    | some d₂ =>
      have h : Talks (page p P) (isAnswer p) d₂ (giving ans 0 (c.got + n)) (c.seen.map (seenOf p G) ++ seen') o := h
      rw [seen] at h; exact h

/-- At a place where the run asks for an answer it gets the next one. -/
theorem talks_asks {ans : Nat → Host.Choice} {d d' : Config (Page.M p) (hostOps (Page.M p))} {f : Host.Choice → Option (Config (Page.M p) (hostOps (Page.M p)))} {j n : Nat} {seen : List Shown}
    {s o : Shown} (hs : step P (hostOps (Page.M p)) d = .needs d f) (no : ∀ ch, isAnswer p ch = false → f ch = none) (hf : f (ans j) = some d')
    (here : shown ((page p P).observe d) = s) (rest : Talks (page p P) (isAnswer p) d' (giving ans (j + 1) n) seen o) :
    Talks (page p P) (isAnswer p) d (giving ans j (n + 1)) (s :: seen) o := by
  subst here
  exact .asks (S := page p P) .here hs no hf rest

/-- The same where the run has come behind a loop: what the course remembers of the first script is the same. -/
theorem Says.before_behind {d₂ : Option (Config (Page.M p) (hostOps (Page.M p)))} {ans : Nat → Host.Choice} {read : Text → Option Json.Value} {c : Course} {b : Behind}
    {d' : Config (Page.M p) (hostOps (Page.M p))} (h : Says p P d₂ ans (c.behind b) G d') (hc : Comes P (hostOps (Page.M p)) d d') (is : c.Is p read ans K F) (hl : Later K K' F G) : Says p P d₂ ans c F d :=
  Says.before hc is hl h

/-- What the check says of each state behind a loop. -/
theorem each_behind {budget : Nat} {second : Option Small} {c : Course} : ∀ (plans : List Plan) {bs : List Behind}, checkBehind (p := p) P budget second plans c bs = true →
    ∀ (i : Nat) (b : Behind), bs[i]? = some b → ∃ plan ∈ plans, check (p := p) P budget second plan (c.behind b) b.known b.next b.state = true
  | [], bs, h, i, b, hi => by
    unfold checkBehind at h
    rw [List.isEmpty_iff.1 h] at hi; cases hi
  | plan :: plans, [], h, i, b, hi => by cases hi
  | plan :: plans, b' :: bs, h, i, b, hi => by
    simp only [checkBehind, bothAtOnce_eq, Bool.and_eq_true] at h
    cases i with
    | zero => cases hi; exact ⟨plan, List.mem_cons_self, h.1⟩
    | succ i => obtain ⟨q, hq, h⟩ := each_behind plans h.2 i b hi; exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-- What the check says of each form. -/
theorem each_form {budget : Nat} {second : Option Small} {c : Course} {call : Call} {b : Small} {known : Leaves} : ∀ (plans : List Plan) {fs : List Answer},
    checkEach (p := p) P budget second plans c K k call b known fs = true → ∀ f ∈ fs, f.isPlain = true ∧ let B := call.base known k f
      ∃ plan ∈ plans, (call.after b (.normal (.record b.store.size)) (valueCells B b.store.size k f)).whole (p := p)
        (K.more b.store.size k (valueCells B b.store.size k f) (Json.small B (b.store.size + 1) k f).shapes) b.store = true ∧
        check (p := p) P budget second plan { c with readings := readAs call.text known k f :: c.readings }
          (K.more b.store.size k (valueCells B b.store.size k f) (Json.small B (b.store.size + 1) k f).shapes)
          (k + (Json.small B (b.store.size + 1) k f).shapes.length) (call.after b (.normal (.record b.store.size)) (valueCells B b.store.size k f)) = true
  | [], fs, h, f, hf => by
    unfold checkEach at h
    rw [List.isEmpty_iff.1 h] at hf; cases hf
  | plan :: plans, [], h, f, hf => by cases hf
  | plan :: plans, g :: fs, h, f, hf => by
    simp only [checkEach, bothAtOnce_eq, Bool.and_eq_true] at h
    obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨h₀, plan, List.mem_cons_self, h₁, h₂⟩
    · obtain ⟨hp, q, hq, h⟩ := each_form plans h₃ f hf
      exact ⟨hp, q, List.mem_cons_of_mem _ hq, h⟩

/-- spec 027 FR6, FR8: where the check says yes to a plan, this is so for every list of answers. What `JSON.parse` does is taken for granted: each text is the JSON value
that `read` says. -/
theorem check_sound (right : ∀ s ∈ (Summary.all : List (Summary (Page.M p))), s.Right P) (has : Matching.HasMatching P) {read : Text → Option Json.Value}
    (json : ParsesAs (p := p) (answers := Intl.Zones.answers p) read P (hostOps (Page.M p))) {ans : Nat → Host.Choice} (ok : ∀ i, isAnswer p (ans i) = true) {budget : Nat}
    {d₂ : Option (Config (Page.M p) (hostOps (Page.M p)))} {second : Option Small} (two : d₂.isSome = second.isSome)
    (begins : ∀ d a₂, d₂ = some d → second = some a₂ → smallOf d = some a₂ ∧ Whole p nothingYet a₂ ∧ a₂.store.size ≤ firstUnknown) :
    ∀ (plan : Plan) {c : Course} {K : Knowledge sorts} {k : Nat} {a : Small} {F : Filling sorts} {d : Config (Page.M p) (hostOps (Page.M p))}, check (p := p) P budget second plan c K k a = true →
      At (p := p) K k a F d → Whole p K a → c.Is p read ans K F → Says p P d₂ ans c F d
  | .ends, c, K, k, a, F, d, hc, h, hw, is => by
    unfold check at hc
    split at hc
    case h_2 => cases hc
    next x hr =>
    cases runs_sound right h hw hr with
    | ends hd hs hG hK hu =>
    have later := Later.moved (K := K) hG h.knows.unknown_ne
    split at hc
    · next last hl =>
      obtain ⟨hg, he⟩ := Bool.and_eq_true_iff.1 hc
      have hg := Nat.beq_eq.mp hg
      have he := of_decide_eq_true he
      unfold Says
      rw [hl]
      show Talks (page p P) (isAnswer p) _ (giving ans c.got (c.texts.length - c.got)) ((c.seen.drop c.got).map (seenOf p F)) (seenOf p F last)
      rw [hg, Nat.sub_self, List.drop_eq_nil_of_le (Nat.le_of_eq is.size)]
      have : seenOf p F last = shown ((page p P).observe _) := (seen_later (is.last last hl) later).trans (by rw [← he]; exact (shows (P := P) (a := ofConf x) hu.host.logged).symm)
      rw [this]
      exact .ends hd hs
    · next hl =>
      obtain ⟨hn, hq⟩ := Bool.and_eq_true_iff.1 hc
      have hn : d₂ = none := by
        cases d₂ with
        | none => rfl
        | some => rw [Option.isNone_iff_eq_none.1 hn] at two; cases two
      subst hn
      unfold Says
      rw [hl]
      refine ⟨0, [], _, .ends hd hs, fun s hm => ?_⟩
      rw [List.mem_singleton.1 hm, shows (P := P) (a := ofConf x) hu.host.logged]
      exact quiet_log (p := p) (by simpa [Small.isQuiet] using hq)
  | .next rest, c, K, k, a, F, d, hc, h, hw, is => by
    unfold check at hc
    split at hc
    case h_2 => cases hc
    next x hr =>
    cases runs_sound right h hw hr with
    | @ends _ _ _ G _ hd hs hG hK hu =>
    have later := Later.moved (K := K) hG h.knows.unknown_ne
    split at hc
    case h_2 => cases hc
    next hl =>
    next a₂ =>
    obtain ⟨hc, hrest⟩ := Bool.and_eq_true_iff.1 hc
    obtain ⟨hwx, hlast⟩ := Bool.and_eq_true_iff.1 hc
    cases d₂ with
    | none => cases two
    | some d₂' =>
      obtain ⟨hs₂, hw₂, size₂⟩ := begins d₂' a₂ rfl rfl
      have grown := (whole_spec hw.store (.refl K) hwx).2
      have hx : At (p := p) K k (ofConf x) _ _ := .of_under hK h.closed (h.plain.moved hG grown) h.below h.above h.begins h.marks hu
      obtain ⟨at₂, whole₂⟩ := hx.again hs₂ hw₂ size₂
      have later₂ := later.trans (later_again hx)
      have less : K.Less (ofUnknowns K) := ⟨fun _ h => h, fun _ _ h => h⟩
      have is₂ : Course.Is p read ans { c with got := 0, last := some (ofConf x).log } (ofUnknowns K) (Answers.again K G) := {
        texts := (is.later later₂ less).texts
        readings := (is.later later₂ less).readings
        seen := (is.later later₂ less).seen
        last := fun log e => by cases e; exact lasting_later hlast less
        facts := (is.later later₂ less).facts
        loops := (is.later later₂ less).loops
        size := is.size
        first := nofun
        got := Nat.zero_le _ }
      have says := check_sound right has json ok two begins rest hrest at₂ whole₂ is₂
      unfold Says at says ⊢
      rw [hl]
      have says : Talks (page p P) (isAnswer p) d₂' (giving ans 0 (c.texts.length - 0)) ((c.seen.drop 0).map (seenOf p (Answers.again K G))) (seenOf p (Answers.again K G) (ofConf x).log) := says
      refine ⟨0, [], _, .ends hd hs, ?_⟩
      show Talks (page p P) (isAnswer p) d₂' (giving ans 0 (c.got + 0)) (c.seen.map (seenOf p F) ++ []) _
      rw [List.append_nil, Nat.add_zero, is.first hl, shows (P := P) (a := ofConf x) hu.host.logged, seen_later hlast (later_again hx)]
      have seen : c.seen.map (seenOf p F) = c.seen.map (seenOf p (Answers.again K G)) := List.map_congr_left fun log hm => seen_later (is.seen log hm) later₂
      rw [seen]
      exact says
  | .term t rest, c, K, k, a, F, d, hc, h, hw, is => by
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨ht, hk⟩, size⟩, hc⟩ := hc
    obtain ⟨h', later⟩ := h.also hw ht (Nat.beq_eq.mp hk) (Nat.ble_eq.mp size)
    exact (check_sound right has json ok two begins rest hc h' (hw.less (also_less K t)) (is.later later (also_less K t))).before .here is later
  | .ask op args yes no, c, K, k, a, F, d, hc, h, hw, is => by
    simp only [check, bothAtOnce_eq, Bool.and_eq_true] at hc
    obtain ⟨hq, hy, hn⟩ := hc
    split at hq
    case h_2 => cases hq
    next ss hs =>
    obtain ⟨b, h⟩ := h.assume hs hq
    have later : Later K (Knowledge.assume (M := Page.M p) K op args b) F F := ⟨(assume_less (p := p) K op args b).shape, fun _ _ => rfl, fun _ hr => ⟨hr, rfl⟩⟩
    have is' := is.later later (assume_less (p := p) K op args b)
    cases b with
    | true => exact check_sound right has json ok two begins yes hy h (hw.less (assume_less K op args true)) is'
    | false => exact check_sound right has json ok two begins no hn h (hw.less (assume_less K op args false)) is'
  | .never vs why, c, K, k, a, F, d, hc, h, hw, is => by
    unfold check at hc
    have no : 0 ≤ (-1 : Int) + 0 := proves_sound (M := Page.M p) h.knows (facts := c.facts) (fun f hf => (is.facts f hf).2) hc
    omega
  | .loop l rest, c, K, k, a, F, d, hc, h, hw, is => by
    unfold check at hc
    split at hc
    case h_2 => cases hc
    next bs hb =>
    obtain ⟨i, b, d', G, hi, comes, here⟩ := Loop.behind_sound right h hw (fun f hf => (is.facts f hf).2) hb
    obtain ⟨plan, hm, hc⟩ := each_behind rest hc i b hi
    exact (check_sound right has json ok two begins plan hc here.at_ here.whole (is.behind here)).before_behind comes is here.later
  | .stays before, c, K, k, a, F, d, hc, h, hw, is => by
    unfold check at hc
    split at hc
    case h_2 => cases hc
    next round values hl =>
    obtain ⟨_, ws, goes⟩ := is.loops _ (List.mem_of_getElem? hl)
    exact absurd goes (staysIn_sound (p := p) h.knows hc ws)
  | .go steps rest, c, K, k, a, F, d, hc, h, hw, is => by
    unfold check at hc
    split at hc
    case h_2 => cases hc
    next b hr =>
    obtain ⟨hb, hc⟩ := Bool.and_eq_true_iff.1 hc
    obtain ⟨d', G, comes, here, whole, later⟩ := goes_sound right h hw hr hb
    exact (check_sound right has json ok two begins rest hc here whole (is.later later (.refl K))).before comes is later
  | .look rest, c, K, k, a, F, d, hc, h, hw, is => by
    unfold check at hc
    split at hc
    case h_2 => cases hc
    next x hr =>
    dsimp only at hc
    split at hc
    case h_2 => cases hc
    next l hl =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hwb, size⟩, hm⟩, hwa⟩, hc⟩ := hc
    obtain ⟨hw', grown⟩ := whole_spec hw.store (.refl K) hwb
    cases runs_sound right h hw hr with
    | @sees _ _ G hd hG hK hu _ =>
    have hb : At (p := p) K k (ofConf x) G _ := .of_under hK h.closed (h.plain.moved hG grown) h.below h.above h.begins h.marks hu
    have moved := Later.moved (K := K) hG h.knows.unknown_ne
    obtain ⟨d', G', comes, here, later⟩ := hb.look hw' (Nat.ble_eq.mp size) hm has hl
    have less := l.knows_less K k (ofConf x)
    have isG' := (is.later moved (.refl K)).later later less
    exact ((check_sound right has json ok two begins rest hc here (whole_spec hw'.store less hwa).1 isG').before comes (is.later moved (.refl K)) later).before hd is moved
  | .answer next, c, K, k, a, F, d, hc, h, hw, is => by
    unfold check at hc
    split at hc
    case h_2 => cases hc
    next x hr =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hwb, size⟩, hc⟩ := hc
    obtain ⟨hw', grown⟩ := whole_spec hw.store (.refl K) hwb
    cases runs_sound right h hw hr with
    | @waits _ _ _ G _ hd hG hK hu hn =>
    have hb : At (p := p) K k (ofConf x) G _ := .of_under hK h.closed (h.plain.moved hG grown) h.below h.above h.begins h.marks hu
    have moved := Later.moved (K := K) hG h.knows.unknown_ne
    have isG := is.later moved (.refl K)
    refine Says.before (K' := K) (G := G) hd is moved ?_
    have here := shows (P := P) hb.host
    split at hc
    · -- the first script gets the next text
      next hl =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hq, hlog⟩, hc⟩ := hc
      split at hc
      case h_2 => cases hc
      next a' ha =>
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (ok c.got)
      obtain ⟨G', hG', hu', later⟩ := hb.text hw' (Nat.ble_eq.mp size) t (textOf_length ht)
      obtain ⟨f, d', hs, no, hf, at', hwa⟩ := hG'.waits ht hu' ha
      have less := more_less K (ofConf x).store.size k [] [.string (mostUnits (Page.M p))]
      have isG' := isG.later later less
      have whole := (whole_spec hw'.store less hwa).1
      have known : ((withText p K (ofConf x).store.size k).shape k).isSome = true := by
        show ((atFrom k [Shape.string (mostUnits (Page.M p))] k).or _).isSome = true
        rw [show atFrom k [Shape.string (mostUnits (Page.M p))] k = some _ from (atFrom_add k _ 0).trans rfl]; rfl
      have next_ : Course.Is p read ans { c with texts := c.texts ++ [k], got := c.got + 1, seen := c.seen ++ [(ofConf x).log] } (withText p K (ofConf x).store.size k) G' := {
        texts := fun i r hi => by
          rcases getElem?_either hi with hi | ⟨j, rfl, hj⟩
          · exact isG'.texts i r hi
          · cases j with
            | zero => cases hj; exact ⟨known, t, by rw [Nat.add_zero, ← is.first hl]; exact ht, G'.val_sym_unknown hu'⟩
            | succ j => cases hj
        readings := isG'.readings
        seen := fun log hm => (List.mem_append.1 hm).elim (isG'.seen log) fun hm => by rw [List.mem_singleton.1 hm]; exact lasting_later hlog less
        last := fun log e => by rw [show c.last = some log from e] at hl; cases hl
        facts := isG'.facts
        loops := isG'.loops
        size := by simp only [List.length_append, List.length_singleton]; rw [is.size]
        first := fun _ => by simp only [List.length_append, List.length_singleton]; rw [is.first hl]
        got := by simp only [List.length_append, List.length_singleton]; rw [is.first hl]; exact Nat.le_refl _ }
      have says := check_sound right has json ok two begins next hc at' whole next_
      unfold Says at says ⊢
      simp only [hl] at says ⊢
      obtain ⟨n, seen, o, talks, says⟩ := says
      have same : seenOf p G' (ofConf x).log = seenOf p G (ofConf x).log := (seen_later hlog later).symm
      refine ⟨n + 1, seenOf p G (ofConf x).log :: seen, o, ?_, ?_⟩
      · exact talks_asks hs no hf here talks
      · cases d₂ with
        | none =>
          intro s hm
          rcases List.mem_cons.1 hm with rfl | hm
          · exact says _ List.mem_cons_self
          · rcases List.mem_cons.1 hm with rfl | hm
            · have hq : (ofConf x).isQuiet = true := by
                rcases Bool.or_eq_true_iff.1 hq with hq | hq
                · rw [← two] at hq; cases hq
                · exact hq
              exact quiet_log (p := p) (by simpa [Small.isQuiet] using hq)
            · exact says s (List.mem_cons_of_mem _ hm)
        | some d₂ =>
          have says : Talks (page p P) (isAnswer p) d₂ (giving ans 0 (c.got + 1 + n)) ((c.seen ++ [(ofConf x).log]).map (seenOf p G') ++ seen) o := says
          show Talks (page p P) (isAnswer p) d₂ (giving ans 0 (c.got + (n + 1))) (c.seen.map (seenOf p G) ++ seenOf p G (ofConf x).log :: seen) o
          have seen' : c.seen.map (seenOf p G') = c.seen.map (seenOf p G) := List.map_congr_left fun log hm => (seen_later (isG.seen log hm) later).symm
          rw [List.map_append, seen', List.map_cons, List.map_nil, same, List.append_assoc] at says
          rw [show c.got + (n + 1) = c.got + 1 + n by omega]
          exact says
    · -- the second script gets a text that the first one got
      next last hl =>
      split at hc
      case h_2 => cases hc
      next r hr' =>
      obtain ⟨hlog, hc⟩ := Bool.and_eq_true_iff.1 hc
      have hlog := of_decide_eq_true hlog
      split at hc
      case h_2 => cases hc
      next a' ha =>
      obtain ⟨_, t, ht, hv⟩ := isG.texts _ r hr'
      have hu' : G.unknown r = some ⟨.str ((Page.M p).strOfUnits t), rfl⟩ := by
        cases hu : G.unknown r with
        | none => rw [G.val_sym hu] at hv; cases hv
        | some w => rw [G.val_sym_unknown hu] at hv; exact congrArg some (LanguageValue.same hv)
      obtain ⟨f, d', hs, no, hf, at', hwa⟩ := hb.waits ht hu' ha
      have whole := (whole_spec hw'.store (.refl K) hwa).1
      have lt := (List.getElem?_eq_some_iff.1 hr').1
      have next_ : Course.Is p read ans { c with got := c.got + 1 } K G :=
        { isG with
          first := fun e => by rw [show c.last = none from e] at hl; cases hl
          got := lt }
      have says := check_sound right has json ok two begins next hc at' whole next_
      unfold Says at says ⊢
      simp only [hl] at says ⊢
      have drop : c.seen.drop c.got = (ofConf x).log :: c.seen.drop (c.got + 1) := by
        obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 hlog
        rw [List.drop_eq_getElem_cons hi, e]
      rw [drop, List.map_cons, show c.texts.length - c.got = c.texts.length - (c.got + 1) + 1 by omega]
      exact talks_asks hs no hf here says
  | .parse asked error each, c, K, k, a, F, d, hc, h, hw, is => by
    unfold check at hc
    split at hc
    case h_2 => cases hc
    next x hr =>
    dsimp only at hc
    split at hc
    case h_2 => cases hc
    next call hcall =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hwb, size⟩, hm⟩, herr⟩, heach⟩ := hc
    obtain ⟨hw', grown⟩ := whole_spec hw.store (.refl K) hwb
    cases runs_sound right h hw hr with
    | @sees _ _ G hd hG hK hu _ =>
    have hb : At (p := p) K k (ofConf x) G _ := .of_under hK h.closed (h.plain.moved hG grown) h.below h.above h.begins h.marks hu
    have moved := Later.moved (K := K) hG h.knows.unknown_ne
    have isG := is.later moved (.refl K)
    refine Says.before (K' := K) (G := G) hd is moved ?_
    have each_ : ∀ f, formOf (c.before call.text) = some f → checkEach (p := p) P budget second each c K k call (ofConf x) (knownOf (c.before call.text)) (formsFrom f asked) = true := by
      intro f hf
      rw [hf] at heach; exact heach
    obtain ⟨d', G', comes, agree, here⟩ := hb.parse hw' (Nat.ble_eq.mp size) hm json hcall (fun r hr => before_is isG r hr)
      (match formOf (c.before call.text) with | some f => formsFrom f asked | none => []) fun v some_ has_ => by
        cases hbefore : c.before call.text with
        | none =>
          rw [hbefore] at each_
          obtain ⟨g, hg, hv⟩ := covers_from asked (.any v)
          exact ⟨g, hg, (each_form each (each_ _ rfl) g hg).1, hv⟩
        | some r =>
          obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (some_ r hbefore)
          rw [hbefore] at each_
          have e : formOf (some r) = some f := hf
          rw [e]
          obtain ⟨g, hg, hv⟩ := covers_from asked (has_ r f hbefore hf)
          exact ⟨g, hg, (each_form each (each_ f e) g hg).1, hv⟩
    rcases here with ⟨none_, here, read_⟩ | ⟨f, hf, here, read_⟩
    · have less := more_less K (ofConf x).store.size k (errorCells call.error (ofConf x).store.size) []
      have later : Later K _ G G' := .of_agree less agree
      have may : mayFail (c.before call.text) = true := by
        cases hbefore : c.before call.text with
        | none => rfl
        | some r => show r.form.isNone = true; rw [none_ r hbefore]; rfl
      rw [may] at herr
      obtain ⟨hw₁, hc₁⟩ := Bool.and_eq_true_iff.1 (show _ = true from herr)
      have isG' := isG.later later less
      have next_ : Course.Is p read ans { c with readings := { text := call.text, form := none } :: c.readings } _ G' :=
        { isG' with readings := fun r hr => (List.mem_cons.1 hr).elim (fun e => e ▸ read_) (isG'.readings r) }
      exact (check_sound right has json ok two begins error hc₁ here (whole_spec hw'.store less hw₁).1 next_).before comes isG later
    · cases hform : formOf (c.before call.text) with
      | none => rw [hform] at hf; cases hf
      | some g =>
        rw [hform] at hf
        obtain ⟨_, plan, hm, hw₂, hc₃⟩ := each_form each (each_ g hform) f hf
        have less := more_less K (ofConf x).store.size k (valueCells (call.base (knownOf (c.before call.text)) k f) (ofConf x).store.size k f)
          (Json.small (call.base (knownOf (c.before call.text)) k f) ((ofConf x).store.size + 1) k f).shapes
        have later : Later K _ G G' := .of_agree less agree
        have isG' := isG.later later less
        have next_ : Course.Is p read ans { c with readings := readAs call.text (knownOf (c.before call.text)) k f :: c.readings } _ G' :=
          { isG' with readings := fun r hr => (List.mem_cons.1 hr).elim (fun e => e ▸ read_) (isG'.readings r) }
        exact (check_sound right has json ok two begins plan hc₃ here (whole_spec hw'.store less hw₂).1 next_).before comes isG later

/-! ## Whole pages -/

/-- No address leads out of a page where it begins to ask for answers. -/
def Small.fresh (p : EcmaEngine.Profile) (a : Small) : Bool :=
  withinStore nothingYet a.store.size a.store && a.frames.all (nothingYet.withinFrame a.store.size) && a.context.all (fun r => Nat.blt r a.store.size) && Nat.blt a.agent a.store.size &&
    nothingYet.withinJobs a.store.size a.jobs && a.log.all (nothingYet.withinSaid (M := Page.M p) a.store.size) && Nat.ble a.store.size firstUnknown

theorem fresh_spec {a : Small} (h : a.fresh p = true) : Whole p nothingYet a ∧ a.store.size ≤ firstUnknown := by
  simp only [Small.fresh, Bool.and_eq_true] at h
  exact ⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, Nat.blt_eq.mp h.1.1.1.2, h.1.1.2, h.1.2⟩, Nat.ble_eq.mp h.2⟩

/-- Where a script asks for its first answer, as a run with unknowns, if it gets there within the budget. -/
def startOf (P : Machine.Program) (budget : Nat) (src : Source) : Option Small :=
  match comesTo P budget ((page p P).start src) with
  | some d => match smallOf d with
    | some a => match a.fresh p with
      | true => some a
      | false => none
    | none => none
  | none => none

theorem startOf_spec {budget : Nat} {src : Source} {a : Small} (h : startOf (p := p) P budget src = some a) :
    ∃ d, Comes P (hostOps (Page.M p)) ((page p P).start src) d ∧ smallOf d = some a ∧ Whole p nothingYet a ∧ a.store.size ≤ firstUnknown := by
  unfold startOf at h
  split at h
  case h_2 => cases h
  next d hd =>
  split at h
  case h_2 => cases h
  next b hb =>
  split at h
  case h_2 => cases h
  next hf =>
  cases h
  exact ⟨d, comesTo_sound hd, hb, fresh_spec hf⟩

/-- Whether the plan is one for a page that asks for its first answer there. -/
def checkFrom (P : Machine.Program) (budget : Nat) (start : Option Small) (plan : Plan) : Bool :=
  match start with
  | some a => check (p := p) P budget none plan {} nothingYet firstUnknown a
  | none => false

/-- Whether the plan is one for two scripts that ask for their first answers there. -/
def checkTwoFrom (P : Machine.Program) (budget : Nat) (start start₂ : Option Small) (plan : Plan) : Bool :=
  match start, start₂ with
  | some a, some a₂ => check (p := p) P budget (some a₂) plan {} nothingYet firstUnknown a
  | _, _ => false

/-- Whether the plan is one for a page, in one engine, and no case of it comes to an error that nobody catches. Whoever has run the page to its first answer already asks
`checkFrom`. -/
def checkPage (P : Machine.Program) (budget : Nat) (src : Source) (plan : Plan) : Bool := checkFrom (p := p) P budget (startOf (p := p) P budget src) plan

/-- Whether the plan is one for two scripts, in one engine, and they show the same in each case of it. -/
def checkTwo (P : Machine.Program) (budget : Nat) (src out : Source) (plan : Plan) : Bool :=
  checkTwoFrom (p := p) P budget (startOf (p := p) P budget src) (startOf (p := p) P budget out) plan

/-- Nothing is remembered where the first script begins. -/
theorem begins_empty (read : Text → Option Json.Value) (ans : Nat → Host.Choice) : Course.Is p read ans {} nothingYet asItIs where
  texts _ _ h := by cases h
  readings _ h := absurd h List.not_mem_nil
  seen _ h := absurd h List.not_mem_nil
  last _ h := by cases h
  size := rfl
  first _ := rfl
  got := Nat.le_refl _
  facts _ h := absurd h List.not_mem_nil
  loops _ h := absurd h List.not_mem_nil

/-- An answer that fits into every page: the empty text. -/
theorem empty_fits (p : EcmaEngine.Profile) : isAnswer p (sends "") = true := by
  have units : Source.ofString "" = [] := rfl
  have utf8 : String.fromUTF8? "".toUTF8 = some "" := by decide
  unfold isAnswer sends textOf?
  simp only [utf8, units, List.length_nil, Nat.ble_eq_true_of_le (Nat.zero_le _)]
  rfl

/-- Whatever the choices are, a run from there ends, not because the model gives up, and no error is reported that nobody catches. -/
def Safe {M : Model} (S : ScriptRun M) (c : Config M S.H) : Prop := ∀ cs, ∃ how o, S.Ends c cs how o ∧ how.known = true ∧ ∀ e ∈ o.log, e.error? = none

/-- spec 027 FR6: no list of answers leads a page to an error that nobody catches, when the check says yes to a plan for it. -/
theorem checkPage_sound (right : ∀ s ∈ (Summary.all : List (Summary (Page.M p))), s.Right P) (has : Matching.HasMatching P) (json : ParsesJson (p := p) (answers := Intl.Zones.answers p) P (hostOps (Page.M p))) {budget : Nat} {src : Source}
    {plan : Plan} (h : checkPage (p := p) P budget src plan = true) : Safe (page p P) ((page p P).start src) := by
  unfold checkPage checkFrom at h
  split at h
  case h_2 => cases h
  next a ha =>
  obtain ⟨d, hd, hs, hw, _⟩ := startOf_spec ha
  obtain ⟨read, json⟩ := json
  intro cs
  let ans := goOn (S := page p P) (isAnswer p) (sends "") cs
  have says := check_sound (d₂ := none) right has json (ans := ans) (goOn_allowed (S := page p P) (empty_fits p) cs) rfl (fun _ _ h => by cases h) plan h (smallOf_at hs).1 hw (begins_empty read ans)
  obtain ⟨n, seen, o, talks, quiet⟩ := says
  have follows := follows_goOn (S := page p P) (allowed := isAnswer p) (always := sends "") cs n ans 0 fun i => by rw [Nat.zero_add]
  have ends := (Talks.before (S := page p P) hd talks).end cs follows
  have known := endOf_known (S := page p P) (allowed := isAnswer p) cs (giving ans 0 n) seen o
  exact ⟨_, _, ends, known.1, quiet _ known.2⟩

/-- spec 027 FR8, spec 010 FR4: two scripts can stand for each other on this page, whatever the answers are, when the check says yes to a plan for both. -/
theorem checkTwo_sound (right : ∀ s ∈ (Summary.all : List (Summary (Page.M p))), s.Right P) (has : Matching.HasMatching P) (json : ParsesJson (p := p) (answers := Intl.Zones.answers p) P (hostOps (Page.M p))) {budget : Nat} {src out : Source}
    {plan : Plan} (h : checkTwo (p := p) P budget src out plan = true) : (page p P).Interchangeable ((page p P).start src) ((page p P).start out) := by
  unfold checkTwo checkTwoFrom at h
  split at h
  case h_2 => cases h
  next a a₂ ha ha₂ =>
  obtain ⟨d, hd, hs, hw, _⟩ := startOf_spec ha
  obtain ⟨d₂, hd₂, hs₂, hw₂, size₂⟩ := startOf_spec ha₂
  obtain ⟨read, json⟩ := json
  refine interchangeable_of_talks (S := page p P) (allowed := isAnswer p) (always := sends "") (empty_fits p) fun ans ok => ?_
  have says := check_sound (d₂ := some d₂) right has json (ans := ans) ok rfl (fun _ _ e e' => by cases e; cases e'; exact ⟨hs₂, hw₂, size₂⟩) plan h (smallOf_at hs).1 hw (begins_empty read ans)
  obtain ⟨n, seen, o, talks, talks₂⟩ := says
  have talks₂ : Talks (page p P) (isAnswer p) d₂ (giving ans 0 (0 + n)) ([] ++ seen) o := talks₂
  rw [Nat.zero_add, List.nil_append] at talks₂
  exact ⟨n, seen, o, Talks.before (S := page p P) hd talks, Talks.before (S := page p P) hd₂ talks₂⟩

/-! ## In every browser -/

/-- In the engine of each browser, whatever texts the answers are: no error is reported that nobody catches, and no run ends because the model gives up. -/
def NoAnswerBreaks (src : Source) : Prop := ∀ p ∈ Page.browsers, Safe (page p) ((page p).start src)

/-- In the engine of each browser, whatever texts the answers are: two scripts show the same, and neither of them stops because the model gives up. -/
def SameForEveryAnswer (src out : Source) : Prop := ∀ p ∈ Page.browsers, (page p).Interchangeable ((page p).start src) ((page p).start out)

/-- What is taken for granted of `JSON.parse` on this page, in each engine. -/
def JsonIsParsed : Prop := ∀ p ∈ Page.browsers, ParsesJson (p := p) (answers := Intl.Zones.answers p) (program p).plain (hostOps (Page.M p))

/-- spec 027 FR6: no answer breaks a page that has a plan which the check says yes to, in each engine. -/
theorem never_throws (json : JsonIsParsed) {budget : Nat} {src : Source} {plan : EcmaEngine.Profile → Plan}
    (h : ∀ p ∈ Page.browsers, checkPage (p := p) (program p).plain budget src (plan p) = true) : NoAnswerBreaks src := fun p hp =>
  checkPage_sound (Summary.all_right (has_steps p) (Click.has_room p hp) (Click.has_bits p hp)) (has_matching p) (json p hp) (h p hp)

/-- spec 027 FR8: two scripts show the same for every answer when they have a plan which the check says yes to, in each engine. -/
theorem same_for_every_answer (json : JsonIsParsed) {budget : Nat} {src out : Source} {plan : EcmaEngine.Profile → Plan}
    (h : ∀ p ∈ Page.browsers, checkTwo (p := p) (program p).plain budget src out (plan p) = true) : SameForEveryAnswer src out := fun p hp =>
  checkTwo_sound (Summary.all_right (has_steps p) (Click.has_room p hp) (Click.has_bits p hp)) (has_matching p) (json p hp) (h p hp)

end

end Facts.Answers
