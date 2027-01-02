import Facts.Again
import Facts.Linear
import Facts.OneRound
import Facts.Pages.AnswerState
import Facts.SameFrames

/-!
# A loop on a page with unknown answers

A loop that goes round as often as a text is long, or a list, can't be run to its end with unknowns. Here one round is run, from a state in which what the rounds change is unknown, and it has to
come back to such a state. Something has to get less in each round, so the loop has an end (spec 028 DEC-5). What it leaves is a term for both scripts: the value of `Op.rounds` with what the
round does.

A `Loop` says all of that. Whoever makes it is not trusted (`Loop.leaves_sound`).
-/

namespace Facts.Answers

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

/-! ## What is said of a loop -/

/-- Where a value is in a state of a run. -/
inductive Spot where
  /-- a local of an activation: of the innermost one, when the depth is 0 -/
  | «local» (depth i : Nat)
  /-- a variable of an Environment Record -/
  | variable (cell : Ref) (name : Text)
  /-- a field of a Record, or a slot of an object -/
  | field (cell : Ref) (name : Name)
  /-- the value of a data property -/
  | property (cell : Ref) (key : Text)
deriving DecidableEq

/-- How a run comes to the beginning of a round. -/
structure Begins where
  /-- the state, by its place in `Loop.states` -/
  state : Nat
  /-- what each unknown of the round is then -/
  values : List (Val sorts)
  /-- the values that the reasons speak of -/
  about : List (Val sorts) := []
  /-- for each unknown why it isn't below the least value of its shape, and why it isn't above the greatest one, where that isn't known anyway -/
  bounds : List (List (Nat × Why) × List (Nat × Why)) := []
  /-- why each of the facts is so then -/
  facts : List (List (Nat × Why)) := []
  /-- why the first one has got less, by 1 at least. Nobody asks that where the loop begins -/
  less : List (Nat × Why) := []

/-- What a round does: until the next one begins, or until it leaves the loop. Its terms have the numbers behind the unknowns of the round. -/
inductive RoundTree where
  /-- The run goes on for so many steps. -/
  | go (steps : Nat) (rest : RoundTree)
  | term (t : Term sorts) (rest : RoundTree)
  | ask (op : Op) (args : List (Val sorts)) (yes no : RoundTree)
  /-- This case never comes. The reasons may speak of the facts at the beginning of the round. -/
  | never (about : List (Val sorts)) (why : List (Nat × Why))
  /-- The next round begins. -/
  | again (b : Begins)
  /-- The loop is left here. -/
  | left
deriving Inhabited

/-- What is said of a loop, where the run is at the beginning of its first round. -/
structure Loop where
  /-- The unknowns of a round: the shapes of the values that the rounds change. They get the next free numbers, one after the other. -/
  shapes : List Shape
  /-- How many of them the rounds read. These come first, and have the places from 0 on in the `Round`. The others are never read: old values of locals, such as what a statement gave. -/
  reads : Nat
  /-- What the rounds read, too, and never change. These have the places behind them. -/
  fixed : List (Val sorts)
  /-- The states in which a round can begin: which values are where. All else is as it is where the loop begins. Every state has the same round. -/
  states : List (List (Spot × Val sorts))
  /-- What is so at the beginning of each round. The first one gets less in each round. -/
  facts : List (Linear sorts)
  first : Begins
  /-- What the round does, for each of the states. -/
  rounds : List RoundTree

/-! ## States -/

/-- A cell with another value in a variable, in a field, or in a data property. What isn't there stays so. -/
def withVariable (name : Text) (v : Val sorts) (c : Cell) : Cell := match c.bindings.get? name, v.language? with
  | some (.direct _ m s d), some v => { c with bindings := c.bindings.set name (.direct v m s d) }
  | _, _ => c
def withField (name : Name) (v : Val sorts) (c : Cell) : Cell := { c with fields := setIn name v c.fields }
def withProperty (key : Text) (v : Val sorts) (c : Cell) : Cell := match c.props.get? (.str key), v.language? with
  | some (.data _ w e d), some v => { c with props := c.props.set (.str key) (.data v w e d) }
  | _, _ => c

/-- An activation with another value in a local. -/
def withLocal (i : Nat) (v : Val sorts) : Frame sorts → Frame sorts
  | .alg f pc L d => .alg f pc (setLocal L i v) d
  | .resumed c d => .resumed c d

/-- The state with another value at a place. -/
def Small.put (a : Small) : Spot × Val sorts → Small
  | (.«local» depth i, v) => { a with frames := a.frames.modify depth (withLocal i v) }
  | (.variable cell name, v) => { a with store := a.store.change (withVariable name v) cell }
  | (.field cell name, v) => { a with store := a.store.change (withField name v) cell }
  | (.property cell key, v) => { a with store := a.store.change (withProperty key v) cell }

/-- A state in which a round can begin: that where the loop begins, with these values. -/
def Small.placed (a : Small) (values : List (Spot × Val sorts)) : Small := values.foldl Small.put a

/-! ## Some steps -/

section
variable {p : EcmaEngine.Profile} {P : Machine.Program} {K : Knowledge sorts} {k : Nat} {a : Small} {F : Filling sorts} {d : Config (Page.M p) (hostOps (Page.M p))}

/-- Where the run with unknowns is after so many steps, if nobody has to say anything until then. A call that has a summary counts as one. -/
def goes (P : Machine.Program) (steps : Nat) (K : Knowledge sorts) (text : Ref) (a : Small) : Option Small :=
  (follow (answers := Intl.Zones.answers p) K (Knowledge.call (M := Page.M p) K Summary.all P) P (Knowledge.insideAnswers (M := Page.M p) K) false steps a.store
    (a.conf (p := p) K text)).map ofConf

/-- The real run comes there, too, and its unknowns are the same. -/
theorem goes_moved (right : ∀ s ∈ (Summary.all : List (Summary (Page.M p))), s.Right P) (h : At (p := p) K k a F d) (hw : Whole p K a) {steps : Nat} {b : Small}
    (hr : goes (p := p) P steps K k a = some b) (hb : b.whole (p := p) K a.store = true) :
    ∃ d' G, Comes P (hostOps (Page.M p)) d d' ∧ At (p := p) K k b G d' ∧ Whole p K b ∧ Later K K F G ∧ F.Moved G := by
  obtain ⟨w, hw', rfl⟩ := Option.map_eq_some_iff.1 hr
  have lasts : ∀ F : Filling sorts, Lasts (HostUnder (M := Page.M p) F) := fun F _ _ _ _ j h => HostUnder.lasts (M := Page.M p) F j h
  have agrees : HostAgrees (answers := Intl.Zones.answers p) (H := unknownHost (Page.M p) K) (H' := hostOps (Page.M p)) K (Knowledge.insideAnswers (M := Page.M p) K) (HostUnder (M := Page.M p)) :=
    fun hA _ hi h => HostUnder.agree (M := Page.M p) h hA hi
  have skips : Skips (p := p) (answers := Intl.Zones.answers p) (H := unknownHost (Page.M p) K) (H' := hostOps (Page.M p)) nothingBeside K (Knowledge.insideAnswers (M := Page.M p) K)
      (HostUnder (M := Page.M p)) P (Knowledge.call (M := Page.M p) K Summary.all P) :=
    call_skips (p := p) (answers := Intl.Zones.answers p) (H := unknownHost (Page.M p) K) (H' := hostOps (Page.M p)) (Is := nothingBeside) (K := K)
      (host := Knowledge.insideAnswers (M := Page.M p) K) (HR := HostUnder (M := Page.M p)) (P := P) (ss := Summary.all) right (fun F => lasts F) agrees h.closed
  have hosts (F : Filling sorts) (hF : Filling.Knows (M := Page.M p) F K) (nb : F.both = false) : HostGoes (M := Page.M p) (unknownHost (Page.M p) K) (hostOps (Page.M p))
      (fun s _ => standsFor (M := Page.M p) F.unknown s) F (Both nothingBeside F) (HostUnder (M := Page.M p) F) :=
    HostGoes.beside (p := p) (answers := Intl.Zones.answers p) (H := unknownHost (Page.M p) K) (H' := hostOps (Page.M p)) (F := F)
      (to := fun F s _ => standsFor (M := Page.M p) F.unknown s) (HR := HostUnder (M := Page.M p)) (host_goes (M := Page.M p) nb (Exact.fills p _ F) hF)
  obtain ⟨j, d', G, hd, hG, hK, hu, -⟩ := follow_marks (answers := Intl.Zones.answers p) (H := unknownHost (Page.M p) K) (H' := hostOps (Page.M p)) (HR := HostUnder (M := Page.M p))
    (host := Knowledge.insideAnswers (M := Page.M p) K) (to := fun F s _ => standsFor (M := Page.M p) F.unknown s) (Is := nothingBeside) (.refl P) skips lasts h.closed
    hosts hw' hw.store h.knows h.plain.both
    { h.under k with store := nothing_beside.2 (h.under k).store }
  have hu : Under (M := Page.M p) G (Filled G) (HostUnder (M := Page.M p) G) w d' := { hu with store := nothing_beside.1 hu.store }
  obtain ⟨whole, grown⟩ := whole_spec hw.store (.refl K) hb
  exact ⟨d', G, hd.comes, .of_under hK h.closed (h.plain.moved hG grown) h.below h.above h.begins h.marks hu, whole, .moved hG h.knows.unknown_ne, hG⟩

end

/-! ## The check -/

section
variable {p : EcmaEngine.Profile}

/-- The value of an unknown of the round, and every other value as it is. -/
def putValue (us : List (Nat × Shape)) (ys : List (Val sorts)) (v : Val sorts) : Val sorts :=
  match (us.zip ys).find? fun u => decide (standsAt u.1 = v) with
  | some u => u.2
  | none => v

/-- A sum with the values of the unknowns in their places. -/
def putValues (us : List (Nat × Shape)) (ys : List (Val sorts)) (l : Linear sorts) : Linear sorts := { l with terms := l.terms.map fun t => (t.1, putValue us ys t.2) }

/-- Whether a value can stand for an unknown of a round: by what is known, or an integer or a String by the reasons that somebody gives for its bounds. -/
def takesFor (p : EcmaEngine.Profile) (K : Knowledge sorts) (facts : List (Linear sorts)) (about : List (Val sorts)) (v : Val sorts) (s : Shape) (why : List (Nat × Why) × List (Nat × Why)) : Bool :=
  Knowledge.takes (M := Page.M p) K v s || match s with
    | .integer l m => Knowledge.isInteger (M := Page.M p) K v && isThing v &&
      (match l with | some l => Knowledge.proves (M := Page.M p) K facts about why.1 ⟨-l, [(1, v)]⟩ | none => true) &&
      (match m with | some m => Knowledge.proves (M := Page.M p) K facts about why.2 ⟨m, [(-1, v)]⟩ | none => true)
    | .whole l m => Knowledge.isNumber (M := Page.M p) K v && (Knowledge.limits (M := Page.M p) K v).isSome && v.isLanguageValue &&
      (match l with | some l => Knowledge.proves (M := Page.M p) K facts about why.1 ⟨-l, [(1, v)]⟩ | none => true) &&
      (match m with | some m => Knowledge.proves (M := Page.M p) K facts about why.2 ⟨m, [(-1, v)]⟩ | none => true)
    | .string most => Knowledge.isText (M := Page.M p) K v && v.isLanguageValue && Knowledge.proves (M := Page.M p) K facts about why.2 ⟨most, [(-1, v)]⟩
    | _ => false

theorem proves_least {K : Knowledge sorts} {F : Filling sorts} (hF : Filling.Knows (M := Page.M p) F K) {facts : List (Linear sorts)} (hold : ∀ l ∈ facts, 0 ≤ Linear.value (M := Page.M p) F l)
    {about : List (Val sorts)} {why : List (Nat × Why)} {c n a : Int} {v : Val sorts} (h : Knowledge.proves (M := Page.M p) K facts about why ⟨a, [(c, v)]⟩ = true)
    (hn : integerOf (M := Page.M p) (F.val v) = some n) : 0 ≤ a + c * n := by
  have := proves_sound (M := Page.M p) hF hold h
  have e : Linear.value (M := Page.M p) F ⟨a, [(c, v)]⟩ = a + (c * sizeOf (M := Page.M p) (F.val v) + 0) := rfl
  rw [e, sizeOf_integer hn] at this
  omega

theorem takesFor_sound {K : Knowledge sorts} {F : Filling sorts} (hF : Filling.Knows (M := Page.M p) F K) {facts : List (Linear sorts)} (hold : ∀ l ∈ facts, 0 ≤ Linear.value (M := Page.M p) F l)
    {about : List (Val sorts)} {v : Val sorts} {s : Shape} {why : List (Nat × Why) × List (Nat × Why)} (h : takesFor p K facts about v s why = true) :
    Shape.Has (M := Page.M p) s (F.val v) ∧ isThing v = true ∧ (s.isMarked = false → v.isLanguageValue = true) := by
  unfold takesFor at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact takes_sound (M := Page.M p) hF h
  -- the bounds of an integer, by the reasons
  have within_ {l m : Option Int} {n : Int} (hn : integerOf (M := Page.M p) (F.val v) = some n)
      (h₁ : (match l with | some l => Knowledge.proves (M := Page.M p) K facts about why.1 ⟨-l, [(1, v)]⟩ | none => true) = true)
      (h₂ : (match m with | some m => Knowledge.proves (M := Page.M p) K facts about why.2 ⟨m, [(-1, v)]⟩ | none => true) = true) : liesIn l m n = true := by
    rw [liesIn_iff]
    refine ⟨fun a e => ?_, fun b e => ?_⟩
    · subst e; have := proves_least (p := p) hF hold h₁ hn; omega
    · subst e; have := proves_least (p := p) hF hold h₂ hn; omega
  cases s with
  | integer l m =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hi, ht⟩, h₁⟩, h₂⟩ := h
    obtain ⟨n, hn⟩ := isInteger_sound (M := Page.M p) hF hi
    have lies := within_ (show integerOf (M := Page.M p) (F.val v) = some n from (congrArg integerOf hn).trans rfl) h₁ h₂
    have has : Shape.Has (M := Page.M p) (.integer l m) (.math (.int n)) := .integer n lies
    exact ⟨(show F.val v = _ from hn) ▸ has, ht, nofun⟩
  | whole l m =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hi, hl⟩, ht⟩, h₁⟩, h₂⟩ := h
    obtain ⟨⟨a, b⟩, hl⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨n, hn, _⟩ := limits_sound (M := Page.M p) hF hl
    obtain ⟨x, hx⟩ := isNumber_sound (M := Page.M p) hF hi
    have lies := within_ hn h₁ h₂
    have view := wholeOf_iff.1 (show wholeOf (M := Page.M p) x = some n from (congrArg integerOf hx).symm.trans hn)
    have has : Shape.Has (M := Page.M p) (.whole l m) (.num x) := .whole x n lies view
    exact ⟨(show F.val v = _ from hx) ▸ has, isThing_of ht, fun _ => ht⟩
  | string most =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hi, ht⟩, h₁⟩ := h
    obtain ⟨s, hs⟩ := isText_sound (M := Page.M p) hF hi
    have few := proves_sound (M := Page.M p) hF hold h₁
    have e : Linear.value (M := Page.M p) F ⟨most, [(-1, v)]⟩ = most + (-1 * sizeOf (M := Page.M p) (F.val v) + 0) := rfl
    have size : sizeOf (M := Page.M p) (F.val v) = ((Page.M p).strUnits s).length := sizeOf_text (M := Page.M p) hs
    rw [e, size, ← (Page.M p).laws.strLength_eq] at few
    have has : Shape.Has (M := Page.M p) (.string most) (.str s) := .string s (by omega)
    exact ⟨(show F.val v = _ from hs) ▸ has, isThing_of ht, fun _ => ht⟩
  | _ => cases h

instance : DecidableEq (Job sorts)
  | ⟨a, b, c, d⟩, ⟨a', b', c', d'⟩ => decidable_of_iff (a = a' ∧ b = b' ∧ c = c' ∧ d = d') (by simp)

instance : DecidableEq (Jobs sorts)
  | ⟨a, b, c⟩, ⟨a', b', c'⟩ => decidable_of_iff (a = a' ∧ b = b' ∧ c = c') (by simp)

/-- Whether a run that is at `w` is at the beginning of a round, in the state that `b` names. `a` is the run where the loop begins, `K` what is known there, and `K'` what is known at `w`, where
`facts` are so. The unknowns of the round are `us`. -/
def Loop.begins (p : EcmaEngine.Profile) (l : Loop) (us : List (Nat × Shape)) (a : Small) (K K' : Knowledge sorts) (facts : List (Linear sorts)) (b : Begins) (w : Small) : Bool :=
  match l.states[b.state]? with
  | some values => if h : a.store.size ≤ w.store.size then
      let s := a.placed values
      let T := Again.place K us b.values a.store.size w.store.size h
      -- what the round has made more isn't looked at: the cells of the next beginning come behind it
      let here := fun r => !Nat.blt r a.store.size || atFits T r (s.store.cell? r) (w.store.cell? r)
      (Nat.beq b.values.length us.length &&
        (List.range us.length).all (fun i => match us[i]?, b.values[i]? with
          | some u, some v => takesFor p K' facts b.about v u.2 (b.bounds[i]?.getD ([], []))
          | _, _ => false) &&
        (List.range l.facts.length).all fun i => match l.facts[i]? with
          | some f => Knowledge.proves (M := Page.M p) K' facts b.about (b.facts[i]?.getD []) (putValues us b.values f)
          | none => false) &&
      (Nat.beq s.store.size a.store.size && changed a.store s.store here && changed a.store w.store here) &&
      (sameFrames w.frames (s.frames.map T.frame) && decide (w.context = a.context) && decide (w.agent = a.agent) && decide (w.log = a.log) && decide (w.jobs = a.jobs))
    else false
  | none => false

/-! ## What the check says of the beginning of a round -/

theorem put_keeps (a : Small) (x : Spot × Val sorts) : (a.put x).context = a.context ∧ (a.put x).agent = a.agent ∧ (a.put x).log = a.log ∧ (a.put x).jobs = a.jobs := by
  obtain ⟨s, v⟩ := x
  cases s <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Other values in some places change nothing of the rest. -/
theorem placed_keeps : ∀ (values : List (Spot × Val sorts)) (a : Small), (a.placed values).context = a.context ∧ (a.placed values).agent = a.agent ∧ (a.placed values).log = a.log ∧
    (a.placed values).jobs = a.jobs
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | x :: xs, a => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := placed_keeps xs (a.put x)
    obtain ⟨e₁, e₂, e₃, e₄⟩ := put_keeps a x
    exact ⟨h₁.trans e₁, h₂.trans e₂, h₃.trans e₃, h₄.trans e₄⟩

/-- What goes on to be so while rounds go by: what was known before the loop is still the same. -/
structure Old (K : Knowledge sorts) (F G : Filling sorts) : Prop where
  unknown : ∀ r, (K.shape r).isSome = true → G.unknown r = F.unknown r
  marks : ∀ r, (K.marks r).isKnown = true → G.marks r = F.marks r
  unsaid : G.unsaid = F.unsaid

variable {K K' : Knowledge sorts} {k k' : Nat} {a w : Small} {F G : Filling sorts} {d₀ d : Config (Page.M p) (hostOps (Page.M p))} {l : Loop} {b : Begins} {facts : List (Linear sorts)}

/-- What is known in a round. -/
abbrev Loop.known (l : Loop) (p : EcmaEngine.Profile) (K : Knowledge sorts) (k : Nat) : Knowledge sorts := Knowledge.opening (M := Page.M p) K (numbered k l.shapes)

theorem begins_fits (hG : Filling.Knows (M := Page.M p) G K') (hold : ∀ l ∈ facts, 0 ≤ Linear.value (M := Page.M p) G l)
    (h : (List.range (numbered k l.shapes).length).all (fun i => match (numbered k l.shapes)[i]?, b.values[i]? with
          | some u, some v => takesFor p K' facts b.about v u.2 (b.bounds[i]?.getD ([], []))
          | _, _ => false) = true) : Fits (M := Page.M p) G (numbered k l.shapes) b.values := by
  intro u hu
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hu
  have lt := (List.getElem?_eq_some_iff.1 hi).1
  have := List.all_eq_true.1 h i (List.mem_range.2 lt)
  rw [hi] at this
  split at this
  · next u' v e hv =>
    cases e
    have at_ := hi
    rw [numbered_get] at at_
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 at_
    obtain ⟨has, there, lang⟩ := takesFor_sound (p := p) hG hold this
    exact ⟨v, valueAt_numbered hs hv, has, there, lang⟩
  · cases this

theorem opening_sym {us : List (Nat × Shape)} (h : ∀ u ∈ us, firstUnknown ≤ u.1) {r : Nat} (hr : r < firstUnknown) :
    (Knowledge.opening (M := Page.M p) K us).shape r = K.shape r ∧ (Knowledge.opening (M := Page.M p) K us).marks r = K.marks r := by
  have none_ (q : Nat × Shape → Bool) : us.find? (fun u => Nat.beq u.1 r && q u) = none := List.find?_eq_none.2 fun u hu => by
    have := h u hu
    simp only [Bool.and_eq_true, Nat.beq_eq, not_and]
    exact fun e => by omega
  exact ⟨by show (match us.find? fun u => Nat.beq u.1 r && !u.2.isMarked with | some u => some u.2 | none => K.shape r) = _; rw [none_],
    by show (match us.find? fun u => Nat.beq u.1 r && u.2.isMarked with | some u => u.2.ofMark (K.marks r) | none => K.marks r) = _; rw [none_]⟩

/-- More is known in a round than before the loop. -/
theorem opening_less (us : List (Nat × Shape)) : K.Less (Knowledge.opening (M := Page.M p) K us) := by
  refine ⟨fun r h => ?_, fun n r h => ?_⟩
  · show (match us.find? fun (u : Nat × Shape) => Nat.beq u.1 r && !u.2.isMarked with | some u => some u.2 | none => K.shape r).isSome = true
    split
    · rfl
    · exact h
  · show (match us.find? fun (u : Nat × Shape) => Nat.beq u.1 r && u.2.isMarked with | some u => u.2.ofMark (K.marks r) | none => K.marks r).isIn n r = true
    split
    · next u _ => cases u.2 <;> first | exact h | rfl
    · exact h

/-- spec 028 DEC-5: where the check says yes, the real run is at the beginning of a round, in the state that `b` names, and the unknowns of the round are the values that were made for them. All that
was known before the loop is as it was. -/
theorem begins_sound {us : List (Nat × Shape)} (hu : us = numbered k l.shapes) (h₀ : At (p := p) K k a F d₀) (w₀ : Whole p K a) (small : a.store.size ≤ firstUnknown)
    (new : Knowledge.areNew (M := Page.M p) K us = true) (hw : At (p := p) K' k' w G d) (old : Old K F G)
    (hold : ∀ l ∈ facts, 0 ≤ Linear.value (M := Page.M p) G l) (above : ∀ r : Nat, (K'.shape r).isSome = true → firstUnknown ≤ r)
    (hb : l.begins p us a K K' facts b w = true) {values : List (Spot × Val sorts)} (hv : l.states[b.state]? = some values)
    (wa : Whole p (l.known p K k) (a.placed values)) :
    ∃ F₂, At (p := p) (l.known p K k) (k + l.shapes.length) (a.placed values) F₂ d ∧ Old K F F₂ ∧ b.values.length = us.length ∧
      ∀ (i : Nat) (u : Nat × Shape) (y : Val sorts), us[i]? = some u → b.values[i]? = some y → F₂.val (standsAt u) = G.val y := by
  have hu' : ∀ u ∈ us, firstUnknown ≤ u.1 := fun u hm => by subst hu; exact Nat.le_trans h₀.begins (numbered_mem hm).1
  unfold Loop.begins at hb
  rw [hv] at hb
  simp only at hb
  split at hb
  case isFalse => cases hb
  next size =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, sameFrames_iff] at hb
  obtain ⟨⟨⟨⟨length, vals⟩, _⟩, ⟨size', c₁⟩, c₂⟩, ⟨⟨⟨frames, context⟩, agent⟩, log⟩, jobs⟩ := hb
  have fit : Fits (M := Page.M p) G us b.values := by subst hu; exact begins_fits (p := p) hw.knows hold vals
  let T := Again.place K us b.values a.store.size w.store.size size
  let L := Knowledge.opening (M := Page.M p) K us
  have known_ : l.known p K k = L := by show _ = Knowledge.opening (M := Page.M p) K us; rw [hu]
  rw [known_] at wa ⊢
  -- no cell has the number of an unknown
  have apart {m : Bool} (r : Nat) (h : (K.shape r).isSome = true ∨ (K.marks r).isKnown = true ∨ r < a.store.size) : Given.valueAt (S := sorts) m r us b.values = none := by
    refine Given.valueAt_none fun u hm e => ?_
    have n := areNew_spec (M := Page.M p) new hm
    rw [e] at n
    rcases h with h | h | h
    · rw [n.1] at h; cases h
    · rw [n.2] at h; cases h
    · have := hu' u hm; omega
  have plain : ∀ r, (G.comp T).fixed r = false := fun r => by rw [Filling.comp_fixed, hw.plain.fixed]; rfl
  have tells : ∀ r, (G.comp T).secret r = false := fun r => by show (false || G.secret _) = false; rw [hw.plain.secret]; rfl
  have used : ∀ r, K.marks r ≠ .unused := fun r e => by rcases h₀.marks r with h | ⟨h, _⟩ <;> rw [e] at h <;> cases h
  have small_ {r : Nat} (hr : r < a.store.size) : (K.shape r).isSome = false ∧ (L.shape r).isSome = false ∧ (K'.shape r).isSome = false := by
    have lt : r < firstUnknown := by omega
    have n (K₀ : Knowledge sorts) (h : ∀ r : Nat, (K₀.shape r).isSome = true → firstUnknown ≤ r) : (K₀.shape r).isSome = false := by
      cases hs : (K₀.shape r).isSome with
      | false => rfl
      | true => have := h r hs; omega
    have e : L.shape r = K.shape r := (opening_sym (p := p) hu' lt).1
    exact ⟨n K h₀.above, by rw [e]; exact n K h₀.above, n K' above⟩
  have oldIs (r : Nat) (hr : (K.shape r).isSome = true) : G.unknown r ≠ none := by rw [old.unknown r hr]; exact h₀.knows.unknown_ne r hr
  have oldMarks (r : Nat) (hr : (K.marks r).isKnown = true) : G.marks r ≠ none := by
    rw [old.marks r hr]
    have said := h₀.knows.marks r
    cases hk : K.marks r with
    | integer a b => rw [hk] at said; obtain ⟨n, hn, _⟩ := said; rw [hn]; exact nofun
    | _ => rw [hk] at hr; cases hr
  let F₂ := Again.filling L T G
  have knows : Filling.Knows (M := Page.M p) F₂ L :=
    again_knows (p := p) (answers := Intl.Zones.answers p) h₀.knows h₀.closed new old.unknown old.marks fit rfl rfl used (fun (r : Nat) s hs => by
      have hs : (false || G.unsaid (T.addr r) s) = true := hs
      rw [old.unsaid, Bool.false_or] at hs
      by_cases lt : r < a.store.size
      · rw [show T.addr r = r from place_below lt] at hs; exact h₀.knows.unsaid r s hs
      · obtain ⟨j, rfl⟩ : ∃ j, r = a.store.size + j := ⟨r - a.store.size, by omega⟩
        rw [show T.addr (a.store.size + j) = w.store.size + j from place_above j, h₀.plain.unsaid (w.store.size + j) (by omega) s] at hs; cases hs) plain tells
  have closed : Knowledge.Closed (M := Page.M p) L := (h₀.knows.opening h₀.closed new fit.have).2
  -- at the next beginning each value from before the loop is what it was
  have same : Agree K a.store.size G F₂ := again_same (p := p) (answers := Intl.Zones.answers p) (K' := K') rfl L (opening_less us).shape (fun r h => apart r (h.imp id .inr))
    (fun r h => apart r (.inr h)) (fun r hr _ => (small_ hr).2) hw.knows oldIs oldMarks (fun r hr s => by rw [old.unsaid]; exact h₀.plain.unsaid r hr s) hw.plain.secret
  have there (r : Ref) (hr : (L.shape r).isSome = true) : (G.comp T).unknown r ≠ none := by
    have := knows.unknown_ne r hr
    rwa [show F₂.unknown r = (G.comp T).unknown r from ite_eq_left hr] at this
  have new_ : Agree L a.store.size (G.comp T) F₂ := again_agree (p := p) (answers := Intl.Zones.answers p) (K' := K') L there (fun r hr _ => by
    refine ⟨?_, ?_⟩
    · show ((Given.valueAt false r us b.values).bind Val.language?).or (if (K.shape r).isSome = true then _ else none) = none
      rw [apart r (.inr (.inr hr)), (small_ hr).1]; rfl
    · rw [show T.addr r = r from place_below hr]; exact (small_ hr).2.2) hw.knows
  obtain ⟨e₁, e₂, e₃, e₄⟩ := placed_keeps values a
  have filled : Filled F₂ (a.placed values).store d.store :=
    again_filled (K := K) (L := L) (us := us) (ys := b.values) (F₂ := F₂) (T := T) hw.store size' rfl rfl plain (fun r lt h => atFits_spec (fun _ => rfl) ((Bool.or_eq_true_iff.1 h).resolve_left (by rw [Nat.blt_eq.mpr lt]; exact Bool.false_ne_true))) c₁ c₂ same new_ w₀.store wa.store
  have unsaid : F₂.unsaid = F.unsaid := funext fun (r : Nat) => funext fun s => by
    show (false || G.unsaid (T.addr r) s) = F.unsaid r s
    rw [old.unsaid, Bool.false_or]
    by_cases lt : r < a.store.size
    · rw [show T.addr r = r from place_below lt]
    · obtain ⟨j, rfl⟩ : ∃ j, r = a.store.size + j := ⟨r - a.store.size, by omega⟩
      rw [show T.addr (a.store.size + j) = w.store.size + j from place_above j, h₀.plain.unsaid (w.store.size + j) (by omega) s, h₀.plain.unsaid (a.store.size + j) (by omega) s]
  have within_ : (a.placed values).frames.all (L.withinFrame a.store.size) = true := by rw [← size']; exact wa.frames
  refine ⟨F₂, ⟨knows, closed, ⟨rfl, fun r => F₂.shared_of_fixed (plain r), fun r => (Bool.or_eq_false_iff.1 (plain r)).2, tells, fun r hr s => by rw [unsaid]; exact h₀.plain.unsaid r (size' ▸ hr) s⟩, fun r hr => ?_, fun r hr => ?_, Nat.le_trans h₀.begins (Nat.le_add_right _ _),
    fun r => ?_, ?_, ?_, ?_, filled, ?_, ?_, hw.idle⟩, ⟨fun r hr => ?_, fun r hr => ?_, unsaid⟩, length, fun i u y hi hy => ?_⟩
  · have hr : (match us.find? fun (u : Nat × Shape) => Nat.beq u.1 r && !u.2.isMarked with | some u => some u.2 | none => K.shape r).isSome = true := hr
    split at hr
    · next u hm =>
      have e := List.find?_some hm
      simp only [Bool.and_eq_true, Nat.beq_eq] at e
      have := numbered_mem (show u ∈ numbered k l.shapes from hu ▸ List.mem_of_find?_eq_some hm)
      omega
    · have := h₀.below r hr; omega
  · have hr : (match us.find? fun (u : Nat × Shape) => Nat.beq u.1 r && !u.2.isMarked with | some u => some u.2 | none => K.shape r).isSome = true := hr
    split at hr
    · next u hm =>
      have e := List.find?_some hm
      simp only [Bool.and_eq_true, Nat.beq_eq] at e
      have := hu' u (List.mem_of_find?_eq_some hm)
      omega
    · exact h₀.above r hr
  · show (match us.find? fun (u : Nat × Shape) => Nat.beq u.1 r && u.2.isMarked with | some u => u.2.ofMark (K.marks r) | none => K.marks r) = _ ∨
      ((match us.find? fun (u : Nat × Shape) => Nat.beq u.1 r && u.2.isMarked with | some u => u.2.ofMark (K.marks r) | none => K.marks r).isKnown = true ∧ _)
    split
    · next u hm =>
      have e := List.find?_some hm
      simp only [Bool.and_eq_true, Nat.beq_eq] at e
      have := hu' u (List.mem_of_find?_eq_some hm)
      cases hs : u.2 <;> first
        | exact h₀.marks r
        | exact .inr ⟨rfl, by omega⟩
    · exact h₀.marks r
  · have e : w.frames.map G.frame = (a.placed values).frames.map F₂.frame := by
      rw [frames, List.map_map]
      refine Eq.trans (List.map_congr_left fun f _ => (Filling.comp_frame G T f).symm) ?_
      exact new_.frames within_
    exact hw.frames.trans e
  · rw [hw.context, context, e₁]; exact context_agree same w₀.context
  · rw [hw.agent, agent, e₂]; exact same.addr _ w₀.agent
  · rw [e₃, ← log_agree (p := p) same w₀.log, ← log]; exact hw.host
  · rw [e₄]; exact (jobs ▸ hw.jobs).agree same w₀.jobs
  · rw [show F₂.unknown r = (G.comp T).unknown r from ite_eq_left ((opening_less us).shape r hr), again_old (K := K) rfl (apart r (.inl hr)) hr (oldIs r hr)]; exact old.unknown r hr
  · rw [show F₂.marks r = (G.comp T).marks r from rfl, again_marks (K := K) rfl (apart r (.inr (.inl hr))) hr (oldMarks r hr)]; exact old.marks r hr
  · -- an unknown of the round is the value that was made for it
    have at_ := hi
    rw [hu, numbered_get] at at_
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 at_
    have value : Given.valueAt s.isMarked (k + i) us b.values = some y := by rw [hu]; exact valueAt_numbered hs hy
    obtain ⟨v, hv', _, there', lang⟩ := fit (k + i, s) (hu ▸ List.mem_of_getElem? (hu ▸ hi))
    obtain rfl : v = y := Option.some.inj (hv'.symm.trans value)
    unfold standsAt
    cases hm : s.isMarked with
    | true =>
      refine F₂.val_mark (w := G.thing ⟨v, there'⟩) ?_
      exact again_new_marks (K := K) (us := us) (ys := b.values) (w := ⟨v, there'⟩) rfl (by rw [← hm]; exact value)
    | false =>
      have known : (L.shape (k + i)).isSome = true := by
        show (match us.find? fun (u : Nat × Shape) => Nat.beq u.1 (k + i) && !u.2.isMarked with | some u => some u.2 | none => K.shape (k + i)).isSome = true
        have : (us.find? fun (u : Nat × Shape) => Nat.beq u.1 (k + i) && !u.2.isMarked).isSome = true := List.find?_isSome.2 ⟨(k + i, s), hu ▸ List.mem_of_getElem? (hu ▸ hi), by simp [hm]⟩
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 this
        rw [hx]; rfl
      refine F₂.val_sym_unknown (w := G.lang ⟨v, lang hm⟩) ?_
      rw [show F₂.unknown (k + i) = (G.comp T).unknown (k + i) from ite_eq_left known]
      exact again_new (K := K) (us := us) (ys := b.values) (l := ⟨v, lang hm⟩) rfl (by rw [← hm]; exact value)

/-! ## One round -/

/-- The run with unknowns through one round, and what the round does: `none` when something isn't right, and `none` inside when no run comes to any of the leaves. `K₀` is what is known where the
loop begins, `a` the run there, and `us` are the unknowns of the round. `names` are the values that the round may speak of. -/
def walk (p : EcmaEngine.Profile) (P : Machine.Program) (l : Loop) (us : List (Nat × Shape)) (a : Small) (K₀ : Knowledge sorts) (names : Named sorts) :
    RoundTree → Knowledge sorts → (k : Nat) → Small → Option (Option Round)
  | .go steps rest, K, k, w => match goes (p := p) P steps K k w with
    | some w' => match w'.whole (p := p) K w.store with
      | true => walk p P l us a K₀ names rest K k w'
      | false => none
    | none => none
  | .term t rest, K, k, w => match Term.fits (M := Page.M p) K t && Nat.beq t.ref k && Nat.ble w.store.size k with
    | true => walk p P l us a K₀ names rest (Knowledge.also (M := Page.M p) K t) (k + 1) w
    | false => none
  | .ask op args yes no, K, k, w => match Knowledge.shapesOf (M := Page.M p) K args with
    | some ss => match op.asks ss with
      | true => Knowledge.asked? (M := Page.M p) K names op args (walk p P l us a K₀ names yes (Knowledge.assume (M := Page.M p) K op args true) k w)
          (walk p P l us a K₀ names no (Knowledge.assume (M := Page.M p) K op args false) k w)
      | false => none
    | none => none
  | .never about why, K, _, _ => match Knowledge.proves (M := Page.M p) K l.facts about why ⟨-1, []⟩ with
    | true => some none
    | false => none
  | .again b, K, _, w => match l.begins p us a K₀ K l.facts b w &&
        (match l.facts with | f :: _ => Knowledge.proves (M := Page.M p) K l.facts b.about b.less ((f.minus (putValues us b.values f)).plus ⟨-1, []⟩) | [] => false) with
    | true => (Knowledge.atomsOf (M := Page.M p) K names deepest (b.values.take l.reads)).map fun as => some (.again as)
    | false => none
  | .left, K, _, _ => (Knowledge.atomsOf (M := Page.M p) K names deepest ((us.take l.reads).map standsAt)).map fun as => some (.leave as)

/-- The real run is at the beginning of a round, in the state with these values in their places, where the unknowns of the round are what `F` says, and the facts are so. `K` is what was known
before the loop, and `F₀` what the unknowns were then. -/
structure Loop.At (p : EcmaEngine.Profile) (l : Loop) (K : Knowledge sorts) (k : Nat) (a : Small) (F₀ : Filling sorts) (values : List (Spot × Val sorts)) (F : Filling sorts)
    (d : Config (Page.M p) (hostOps (Page.M p))) : Prop where
  at_ : Answers.At (p := p) (l.known p K k) (k + l.shapes.length) (a.placed values) F d
  whole : Whole p (l.known p K k) (a.placed values)
  old : Old K F₀ F
  facts : ∀ f ∈ l.facts, 0 ≤ Linear.value (M := Page.M p) F f

/-- A sum of values of which something is known is the same, when another filling says the same of them. -/
def sumKnown (p : EcmaEngine.Profile) (K : Knowledge sorts) (l : Linear sorts) : Bool := l.terms.all fun t => Knowledge.settled (M := Page.M p) K t.2

theorem value_same {K : Knowledge sorts} {l : Linear sorts} (h : sumKnown p K l = true) (same : ∀ v, Knowledge.settled (M := Page.M p) K v = true → F.val v = G.val v) :
    Linear.value (M := Page.M p) F l = Linear.value (M := Page.M p) G l := by
  have all : ∀ ts : List (Int × Val sorts), (ts.all fun t => Knowledge.settled (M := Page.M p) K t.2) = true → Linear.sum (M := Page.M p) F ts = Linear.sum (M := Page.M p) G ts := by
    intro ts
    induction ts with
    | nil => exact fun _ => rfl
    | cons t ts ih =>
      intro h
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
      show t.1 * sizeOf (M := Page.M p) (F.val t.2) + Linear.sum (M := Page.M p) F ts = t.1 * sizeOf (M := Page.M p) (G.val t.2) + Linear.sum (M := Page.M p) G ts
      rw [ih h₂, same _ h₁]
  unfold Linear.value
  rw [all l.terms h]

/-- A sum with the values in the places of the unknowns is, where these values are, what the sum is at the next beginning. -/
theorem putValues_value {K : Knowledge sorts} {us : List (Nat × Shape)} {ys : List (Val sorts)} {F₂ : Filling sorts} {f : Linear sorts} (length : ys.length = us.length)
    (known : sumKnown p (Knowledge.opening (M := Page.M p) K us) f = true) (are : ∀ (i : Nat) (u : Nat × Shape) (y : Val sorts), us[i]? = some u → ys[i]? = some y → F₂.val (standsAt u) = G.val y)
    (old : ∀ v, Knowledge.settled (M := Page.M p) K v = true → F₂.val v = G.val v) : Linear.value (M := Page.M p) G (putValues us ys f) = Linear.value (M := Page.M p) F₂ f := by
  have one (v : Val sorts) (hv : Knowledge.settled (M := Page.M p) (Knowledge.opening (M := Page.M p) K us) v = true) :
      G.val (putValue us ys v) = F₂.val v := by
    unfold putValue
    split
    · next x hx =>
      have e : standsAt x.1 = v := of_decide_eq_true (List.find?_some (p := fun u : (Nat × Shape) × Val sorts => decide (standsAt u.1 = v)) hx)
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hx)
      obtain ⟨h₁, h₂⟩ := List.getElem?_zip_eq_some.1 hi
      rw [← e]; exact (are i x.1 x.2 h₁ h₂).symm
    · next hn =>
      refine (old v (opening_unsettled (M := Page.M p) hv fun u hu e => ?_)).symm
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hu
      have lt := (List.getElem?_eq_some_iff.1 hi).1
      have mem : (u, ys[i]'(by omega)) ∈ us.zip ys := List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.2 ⟨hi, List.getElem?_eq_getElem (by omega)⟩)
      have := List.find?_eq_none.1 hn _ mem
      exact this (decide_eq_true e)
  have all : ∀ ts : List (Int × Val sorts), (ts.all fun t => Knowledge.settled (M := Page.M p) (Knowledge.opening (M := Page.M p) K us) t.2) = true →
      Linear.sum (M := Page.M p) G (ts.map fun t => (t.1, putValue us ys t.2)) = Linear.sum (M := Page.M p) F₂ ts := by
    intro ts
    induction ts with
    | nil => exact fun _ => rfl
    | cons t ts ih =>
      intro h
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
      have e : G.val (putValue us ys t.2) = F₂.val t.2 := one _ h₁
      show t.1 * sizeOf (M := Page.M p) (G.val (putValue us ys t.2)) + Linear.sum (M := Page.M p) G (ts.map _) = t.1 * sizeOf (M := Page.M p) (F₂.val t.2) + Linear.sum (M := Page.M p) F₂ ts
      rw [ih h₂, e]
  show f.constant + Linear.sum (M := Page.M p) G _ = f.constant + Linear.sum (M := Page.M p) F₂ _
  rw [← all f.terms known]; rfl

/-- The same with the facts: each of those that belong to a round is so at the beginning, and says there what it says of the values that were made. -/
theorem begins_at {us : List (Nat × Shape)} (hu : us = numbered k l.shapes) (h₀ : At (p := p) K k a F d₀) (w₀ : Whole p K a) (small : a.store.size ≤ firstUnknown)
    (new : Knowledge.areNew (M := Page.M p) K us = true) (hw : At (p := p) K' k' w G d) (old : Old K F G) (hold : ∀ l ∈ facts, 0 ≤ Linear.value (M := Page.M p) G l)
    (hb : l.begins p us a K K' facts b w = true) {values : List (Spot × Val sorts)} (hv : l.states[b.state]? = some values)
    (wa : Whole p (l.known p K k) (a.placed values)) (sums : ∀ f ∈ l.facts, sumKnown p (l.known p K k) f = true) :
    ∃ F₂, l.At p K k a F values F₂ d ∧ b.values.length = us.length ∧
      (∀ (i : Nat) (u : Nat × Shape) (y : Val sorts), us[i]? = some u → b.values[i]? = some y → F₂.val (standsAt u) = G.val y) ∧
      ∀ f ∈ l.facts, Linear.value (M := Page.M p) G (putValues us b.values f) = Linear.value (M := Page.M p) F₂ f := by
  obtain ⟨F₂, at_, old₂, length, are⟩ := begins_sound hu h₀ w₀ small new hw old hold hw.above hb hv wa
  have put (f : Linear sorts) (hf : f ∈ l.facts) : Linear.value (M := Page.M p) G (putValues us b.values f) = Linear.value (M := Page.M p) F₂ f := by
    have known : sumKnown p (Knowledge.opening (M := Page.M p) K us) f = true := by rw [hu]; exact sums f hf
    refine putValues_value (p := p) length known are fun v hv => ?_
    have marks (r : Nat) (hr : (K.marks r).isKnown = true) : F₂.marks r = G.marks r := (old₂.marks r hr).trans (old.marks r hr).symm
    exact shapeOf_val (M := Page.M p) (F := F₂) (G := G) (fun r hr => (old₂.unknown r hr).trans (old.unknown r hr).symm) (fun r hr => by rw [old₂.unknown r hr]; exact h₀.knows.unknown_ne r hr) marks hv
  refine ⟨F₂, ⟨at_, wa, old₂, fun f hf => ?_⟩, length, are, put⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
  unfold Loop.begins at hb
  rw [hv] at hb
  simp only at hb
  split at hb
  case isFalse => cases hb
  simp only [Bool.and_eq_true] at hb
  have := List.all_eq_true.1 hb.1.1.2 i (List.mem_range.2 (List.getElem?_eq_some_iff.1 hi).1)
  rw [hi] at this
  rw [← put f hf]; exact proves_sound (M := Page.M p) hw.knows hold this

/-- What is known of a walk through a round, between two of its nodes. `vs` are the values that the round began with, and `F₁` what the unknowns were at its beginning. -/
structure Walks (p : EcmaEngine.Profile) (l : Loop) (us : List (Nat × Shape)) (K₀ : Knowledge sorts) (F₀ F₁ : Filling sorts) (names : Named sorts) (vs : List (Val sorts)) (K : Knowledge sorts)
    (k : Nat) (w : Small) (F : Filling sorts) (d : Config (Page.M p) (hostOps (Page.M p))) : Prop where
  at_ : Answers.At (p := p) K k w F d
  whole : Whole p K w
  old : Old K₀ F₀ F
  names : Named.Are (M := Page.M p) names F K vs
  facts : ∀ f ∈ l.facts, 0 ≤ Linear.value (M := Page.M p) F f
  same : ∀ u ∈ us.take l.reads, F.val (standsAt u) = F₁.val (standsAt u)
  first : ∀ f ∈ l.facts, Linear.value (M := Page.M p) F f = Linear.value (M := Page.M p) F₁ f

/-- Where a walk through a round comes to, for the real run: out of the loop, where it is at the beginning of this round, or to the beginning of the next one. -/
inductive RoundTo (p : EcmaEngine.Profile) (P : Machine.Program) (l : Loop) (us : List (Nat × Shape)) (K₀ : Knowledge sorts) (k₀ : Nat) (a : Small) (F₀ F₁ : Filling sorts) (d : Config (Page.M p) (hostOps (Page.M p))) :
    Went (Page.M p) → Prop where
  | left : RoundTo p P l us K₀ k₀ a F₀ F₁ d (.left (((us.take l.reads).map standsAt).map F₁.val))
  | again {ys : List (Val sorts)} {values : List (Spot × Val sorts)} {F₂ : Filling sorts} {d' : Config (Page.M p) (hostOps (Page.M p))} (hd : Comes P (hostOps (Page.M p)) d d') (mem : values ∈ l.states)
      (next : l.At p K₀ k₀ a F₀ values F₂ d') (length : ys.length = us.length) (are : ∀ (i : Nat) (u : Nat × Shape) (y : Val sorts), us[i]? = some u → ys[i]? = some y → F₂.val (standsAt u) = y)
      (less : match l.facts with | f :: _ => Linear.value (M := Page.M p) F₂ f < Linear.value (M := Page.M p) F₁ f | [] => False) :
      RoundTo p P l us K₀ k₀ a F₀ F₁ d (.again (ys.take l.reads))

section
variable {P : Machine.Program} {K₀ : Knowledge sorts} {k₀ : Nat} {us : List (Nat × Shape)} {F₀ F₁ : Filling sorts} {names : Named sorts} {vs : List (Val sorts)}

/-- The walk goes on, where more is known, or the cells are elsewhere. -/
theorem Walks.later {w' : Small} {d' : Config (Page.M p) (hostOps (Page.M p))} (h : Walks p l us K₀ F₀ F₁ names vs K k w F d) (at_ : Answers.At (p := p) K' k' w' G d') (whole : Whole p K' w')
    (unknown : ∀ r, (K.shape r).isSome = true → F.unknown r = G.unknown r) (marks : ∀ r, (K.marks r).isKnown = true → F.marks r = G.marks r) (unsaid : G.unsaid = F.unsaid)
    (more : ∀ v, Knowledge.settled (M := Page.M p) K v = true → Knowledge.settled (M := Page.M p) K' v = true)
    (known : (∀ r, (K₀.shape r).isSome = true → (K.shape r).isSome = true) ∧ ∀ r, (K₀.marks r).isKnown = true → (K.marks r).isKnown = true)
    (round : ∀ u ∈ us.take l.reads, Knowledge.settled (M := Page.M p) K (standsAt u) = true) (sums : ∀ f ∈ l.facts, sumKnown p K f = true) : Walks p l us K₀ F₀ F₁ names vs K' k' w' G d' := by
  have same (v : Val sorts) (hv : Knowledge.settled (M := Page.M p) K v = true) : F.val v = G.val v := shapeOf_val (M := Page.M p) unknown h.at_.knows.unknown_ne marks hv
  refine ⟨at_, whole, ⟨fun r hr => (unknown r (known.1 r hr)).symm.trans (h.old.unknown r hr), fun r hr => (marks r (known.2 r hr)).symm.trans (h.old.marks r hr), unsaid.trans h.old.unsaid⟩, fun n hn => ?_, fun f hf => ?_,
    fun u hu => (same _ (round u hu)).symm.trans (h.same u hu), fun f hf => ?_⟩
  · obtain ⟨hv, hs⟩ := h.names n hn
    exact ⟨hv.trans (congrArg some (same _ hs)), more _ hs⟩
  · rw [← value_same (p := p) (sums f hf) same]; exact h.facts f hf
  · rw [← value_same (p := p) (sums f hf) same]; exact h.first f hf

/-- Whether a leaf of the tree is one where the loop is left. -/
def RoundTree.leaves : RoundTree → Bool
  | .go _ rest | .term _ rest => rest.leaves
  | .ask _ _ yes no => yes.leaves || no.leaves
  | .never _ _ | .again _ => false
  | .left => true

/-- What is known where a round begins stays known on the way. -/
structure Knows (p : EcmaEngine.Profile) (l : Loop) (us : List (Nat × Shape)) (K₀ K : Knowledge sorts) : Prop where
  shape : ∀ r, (K₀.shape r).isSome = true → (K.shape r).isSome = true
  marks : ∀ r, (K₀.marks r).isKnown = true → (K.marks r).isKnown = true
  round : ∀ u ∈ us.take l.reads, Knowledge.settled (M := Page.M p) K (standsAt u) = true
  sums : ∀ f ∈ l.facts, sumKnown p K f = true

theorem Knows.more (h : Knows p l us K₀ K) (shape : ∀ r, (K.shape r).isSome = true → (K'.shape r).isSome = true) (marks : ∀ r, (K.marks r).isKnown = true → (K'.marks r).isKnown = true)
    (settled : ∀ v, Knowledge.settled (M := Page.M p) K v = true → Knowledge.settled (M := Page.M p) K' v = true) : Knows p l us K₀ K' :=
  ⟨fun r hr => shape r (h.shape r hr), fun r hr => marks r (h.marks r hr), fun u hu => settled _ (h.round u hu), fun f hf => List.all_eq_true.2 fun t ht => settled _ (List.all_eq_true.1 (h.sums f hf) t ht)⟩

/-- spec 028 DEC-5: the real run goes through a round as the one with unknowns does. It comes to the beginning of the next round, or to a leaf where the loop is left, and the `Round` that was read
off goes the same way. Only a tree with such a leaf leads out of the loop. -/
theorem walk_sound (right : ∀ s ∈ (Summary.all : List (Summary (Page.M p))), s.Right P) {a : Small} {d₀ d₁ : Config (Page.M p) (hostOps (Page.M p))} (hu : us = numbered k₀ l.shapes)
    (h₀ : Answers.At (p := p) K₀ k₀ a F₀ d₀) (w₀ : Whole p K₀ a) (small : a.store.size ≤ firstUnknown) (new : Knowledge.areNew (M := Page.M p) K₀ us = true)
    (wholes : ∀ values ∈ l.states, Whole p (l.known p K₀ k₀) (a.placed values)) (sums : ∀ f ∈ l.facts, sumKnown p (l.known p K₀ k₀) f = true) :
    ∀ (t : RoundTree) {K : Knowledge sorts} {k : Nat} {w : Small} {F : Filling sorts} {d : Config (Page.M p) (hostOps (Page.M p))} {r : Option Round},
      walk p P l us a K₀ names t K k w = some r → Walks p l us K₀ F₀ F₁ names vs K k w F d → Knows p l us K₀ K → Comes P (hostOps (Page.M p)) d₁ d →
      ∃ r' went, r = some r' ∧ Round.goes (M := Page.M p) r' vs = some went ∧ RoundTo p P l us K₀ k₀ a F₀ F₁ d₁ went ∧ ∀ ws, went = .left ws → t.leaves = true
  | .go steps rest, K, k, w, F, d, r, hr, h, hk, hd => by
    unfold walk at hr
    split at hr
    case h_2 => cases hr
    next w' hw' =>
    split at hr
    case h_2 => cases hr
    next hb =>
    obtain ⟨d', G, comes, here, whole, -, moved⟩ := goes_moved right h.at_ h.whole hw' hb
    exact walk_sound right hu h₀ w₀ small new wholes sums rest hr (h.later here whole (fun r _ => (congrFun moved.unknown r).symm) (fun r _ => (congrFun moved.marks r).symm) moved.unsaid (fun _ h => h)
      ⟨hk.shape, hk.marks⟩ hk.round hk.sums) hk (hd.trans comes)
  | .term t rest, K, k, w, F, d, r, hr, h, hk, hd => by
    unfold walk at hr
    split at hr
    case h_2 => cases hr
    next ok =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at ok
    obtain ⟨⟨ht, hr'⟩, size⟩ := ok
    have old := also_old (M := Page.M p) h.at_.knows (Term.fits_iff.1 ht)
    have here := (h.at_.also h.whole ht hr' size).1
    exact walk_sound right hu h₀ w₀ small new wholes sums rest hr (h.later here (h.whole.less (also_less K t)) old.1 old.2 rfl (fun _ h => settled_also h) ⟨hk.shape, hk.marks⟩ hk.round hk.sums)
      (hk.more (also_less K t).shape (fun _ h => isKnown_also h) fun _ h => settled_also h) hd
  | .ask op args yes no, K, k, w, F, d, r, hr, h, hk, hd => by
    unfold walk at hr
    split at hr
    case h_2 => cases hr
    next ss hs =>
    split at hr
    case h_2 => cases hr
    next asks =>
    obtain ⟨b, hb⟩ := Op.asks_sound (M := Page.M p) (shapesOf_have (M := Page.M p) h.at_.knows hs) asks
    have hK := h.at_.knows.assume h.at_.plain.both h.at_.closed (by rw [hs]; rfl) hb
    have here : Answers.At (p := p) (Knowledge.assume (M := Page.M p) K op args b) k w F d := { h.at_ with knows := hK.1, closed := hK.2 }
    have settled (v : Val sorts) (hv : Knowledge.settled (M := Page.M p) K v = true) : Knowledge.settled (M := Page.M p) (Knowledge.assume (M := Page.M p) K op args b) v = true := (settled_assume (M := Page.M p) v).trans hv
    have next : Walks p l us K₀ F₀ F₁ names vs (Knowledge.assume (M := Page.M p) K op args b) k w F d :=
      h.later here (h.whole.less (assume_less K op args b)) (fun _ _ => rfl) (fun _ _ => rfl) rfl settled ⟨hk.shape, hk.marks⟩ hk.round hk.sums
    have hk' : Knows p l us K₀ (Knowledge.assume (M := Page.M p) K op args b) := hk.more (fun _ h => h) (fun _ h => h) settled
    -- where the branch of the answer comes to
    have branch : ∃ went, (∀ r', (match b with
          | true => walk p P l us a K₀ names yes (Knowledge.assume (M := Page.M p) K op args true) k w
          | false => walk p P l us a K₀ names no (Knowledge.assume (M := Page.M p) K op args false) k w) = some r' →
        ∃ r'', r' = some r'' ∧ Round.goes (M := Page.M p) r'' vs = some went) ∧ RoundTo p P l us K₀ k₀ a F₀ F₁ d₁ went ∧ ∀ ws, went = .left ws → (RoundTree.ask op args yes no).leaves = true := by
      cases b with
      | true =>
        cases hy : walk p P l us a K₀ names yes (Knowledge.assume (M := Page.M p) K op args true) k w with
        | none => unfold Knowledge.asked? at hr; rw [hy] at hr; cases hr
        | some r' =>
          obtain ⟨r'', went, e, goes, to, out⟩ := walk_sound right hu h₀ w₀ small new wholes sums yes hy next hk' hd
          exact ⟨went, fun _ e' => by cases e'; exact ⟨r'', e, goes⟩, to, fun ws e => by show (yes.leaves || no.leaves) = true; rw [out ws e]; rfl⟩
      | false =>
        cases hn : walk p P l us a K₀ names no (Knowledge.assume (M := Page.M p) K op args false) k w with
        | none =>
          unfold Knowledge.asked? at hr
          rw [hn] at hr
          revert hr
          cases walk p P l us a K₀ names yes (Knowledge.assume (M := Page.M p) K op args true) k w with
          | none => exact fun hr => by cases hr
          | some y => cases y <;> exact fun hr => by cases hr
        | some r' =>
          obtain ⟨r'', went, e, goes, to, out⟩ := walk_sound right hu h₀ w₀ small new wholes sums no hn next hk' hd
          exact ⟨went, fun _ e' => by cases e'; exact ⟨r'', e, goes⟩, to, fun ws e => by show (yes.leaves || no.leaves) = true; rw [out ws e, Bool.or_true]⟩
    obtain ⟨went, goes, to, out⟩ := branch
    obtain ⟨r'', e, hg⟩ := asked_goes (M := Page.M p) h.at_.knows h.names hb hr goes
    exact ⟨r'', went, e, hg, to, out⟩
  | .never about why, K, k, w, F, d, r, hr, h, hk, hd => by
    unfold walk at hr
    split at hr
    case h_2 => cases hr
    next ok =>
    have no : 0 ≤ (-1 : Int) + 0 := proves_sound (M := Page.M p) h.at_.knows h.facts ok
    omega
  | .again b, K, k, w, F, d, r, hr, h, hk, hd => by
    unfold walk at hr
    split at hr
    case h_2 => cases hr
    next ok =>
    obtain ⟨hb, hless⟩ := Bool.and_eq_true_iff.1 ok
    obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨values, hv⟩ : ∃ values, l.states[b.state]? = some values := by
      unfold Loop.begins at hb
      split at hb
      · next values hv => exact ⟨values, hv⟩
      · cases hb
    have mem := List.mem_of_getElem? hv
    obtain ⟨F₂, next, length, are, put⟩ := begins_at (facts := l.facts) hu h₀ w₀ small new h.at_ h.old h.facts hb hv (wholes values mem) sums
    refine ⟨_, .again ((b.values.map F.val).take l.reads), rfl, ?_, .again hd mem next (by rw [List.length_map]; exact length) (fun i u y hi hy => ?_) ?_, nofun⟩
    · show (Atoms.values (M := Page.M p) vs as).map Went.again = _
      rw [atomsOf_sound (M := Page.M p) h.at_.knows h.names has]
      exact congrArg (fun vs => some (Went.again vs)) (List.map_take ..)
    · rw [List.getElem?_map] at hy
      obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 hy
      exact are i u y' hi hy'
    · cases hf : l.facts with
      | nil => rw [hf] at hless; cases hless
      | cons f fs =>
        have mem : f ∈ l.facts := by rw [hf]; exact List.mem_cons_self
        have hold := h.facts
        rw [hf] at hless hold
        have := proves_sound (M := Page.M p) h.at_.knows hold hless
        have e : Linear.value (M := Page.M p) F ((f.minus (putValues us b.values f)).plus ⟨-1, []⟩) =
            Linear.value (M := Page.M p) F f - Linear.value (M := Page.M p) F (putValues us b.values f) + ((-1 : Int) + 0) :=
          (Linear.value_plus (M := Page.M p) _ _).trans (congrArg (· + ((-1 : Int) + 0)) (Linear.value_minus (M := Page.M p) _ _))
        rw [e, put f mem, h.first f mem] at this
        show Linear.value (M := Page.M p) F₂ f < Linear.value (M := Page.M p) F₁ f
        omega
  | .left, K, k, w, F, d, r, hr, h, hk, hd => by
    unfold walk at hr
    obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.1 hr
    refine ⟨_, _, rfl, ?_, .left, fun _ _ => rfl⟩
    show (Atoms.values (M := Page.M p) vs as).map Went.left = _
    rw [atomsOf_sound (M := Page.M p) h.at_.knows h.names has]
    refine congrArg (fun vs => some (Went.left vs)) (List.map_congr_left fun v hv => ?_)
    obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hv
    exact h.same u hu'

end

/-! ## All rounds -/

/-- The values of a round in order: what the rounds read and change, and then what they read and never change. -/
def Loop.names (l : Loop) (us : List (Nat × Shape)) : Named sorts := namesFrom 0 ((us.take l.reads).map standsAt ++ l.fixed)

/-- What one round does, when it's the same one in every state: the trees are as many as the states. -/
def Loop.round? (p : EcmaEngine.Profile) (P : Machine.Program) (l : Loop) (a : Small) (K : Knowledge sorts) (k : Nat) : Option Round :=
  let us := numbered k l.shapes
  let each := (l.states.zip l.rounds).map fun s => walk p P l us a K (l.names us) s.2 (l.known p K k) (k + l.shapes.length) (a.placed s.1)
  match each.findSome? fun r => match r with | some (some r) => some r | _ => none with
  | some r => match each.all (fun r' => decide (r' = some (some r)) || decide (r' = some none)) with
    | true => some r
    | false => none
  | none => none

/-- Whether what is said of a loop fits where the run is: every state leads nowhere out of the store, something is known of all that the rounds and the facts speak of, and the run is at the
beginning of the first round. -/
def Loop.fits (p : EcmaEngine.Profile) (l : Loop) (a : Small) (K : Knowledge sorts) (k : Nat) (facts : List (Linear sorts)) : Bool :=
  let us := numbered k l.shapes
  let L := l.known p K k
  Knowledge.areNew (M := Page.M p) K us && Nat.beq l.states.length l.rounds.length && l.states.all (fun values => (a.placed values).whole (p := p) L a.store) &&
    Nat.ble l.reads l.shapes.length && l.facts.all (sumKnown p L) && ((us.take l.reads).map standsAt ++ l.fixed).all (Knowledge.settled (M := Page.M p) L) && l.fixed.all (Knowledge.settled (M := Page.M p) K) &&
    l.begins p us a K K facts l.first a

/-! ## What the check says of all rounds -/

section
variable {P : Machine.Program}

/-- The walk begins where the round does. -/
theorem Loop.At.walks {us : List (Nat × Shape)} {values : List (Spot × Val sorts)} {F₀ F₁ : Filling sorts} (h : l.At p K k a F₀ values F₁ d)
    (settled : ((us.take l.reads).map standsAt ++ l.fixed).all (Knowledge.settled (M := Page.M p) (l.known p K k)) = true) :
    Walks p l us K F₀ F₁ (l.names us) (((us.take l.reads).map standsAt ++ l.fixed).map F₁.val) (l.known p K k) (k + l.shapes.length) (a.placed values) F₁ d where
  at_ := h.at_
  whole := h.whole
  old := h.old
  names := namesFrom_are (M := Page.M p) fun j w hj => by
    refine ⟨?_, List.all_eq_true.1 settled w (List.mem_of_getElem? hj)⟩
    rw [Nat.zero_add]; exact (List.getElem?_map ..).trans (congrArg (Option.map F₁.val) hj)
  facts := h.facts
  same _ _ := rfl
  first _ _ := rfl

theorem known_knows {us : List (Nat × Shape)} (hu : us = numbered k l.shapes) (new : Knowledge.areNew (M := Page.M p) K us = true) (sums : ∀ f ∈ l.facts, sumKnown p (l.known p K k) f = true)
    (settled : ((us.take l.reads).map standsAt ++ l.fixed).all (Knowledge.settled (M := Page.M p) (l.known p K k)) = true) : Knows p l us K (l.known p K k) where
  shape := by rw [show l.known p K k = Knowledge.opening (M := Page.M p) K us by rw [hu]]; exact (opening_less us).shape
  marks r hr := by rw [show l.known p K k = Knowledge.opening (M := Page.M p) K us by rw [hu]]; exact opening_marks (M := Page.M p) new hr
  round u hu' := List.all_eq_true.1 settled _ (List.mem_append_left _ (List.mem_map_of_mem hu'))
  sums := sums

/-- What the values of a round are that its unknowns stand for, with those that never change. -/
def standing (F : Filling sorts) (vs : List (Val sorts)) : List (Val sorts) := vs.map F.val

/-- Where a round comes to, with these values and those that never change. -/
noncomputable def roundGoes (p : EcmaEngine.Profile) (round : Round) (fixed vs : List (Val sorts)) : Option (Went (Page.M p)) := Round.goes (M := Page.M p) round (vs ++ fixed)

/-- At most so many rounds. -/
noncomputable def roundsGo (p : EcmaEngine.Profile) (round : Round) (fixed : List (Val sorts)) (n : Nat) (vs : List (Val sorts)) : Option (List (Val sorts)) :=
  roundsOf (M := Page.M p) (roundGoes p round fixed) n vs

theorem roundsGo_left {round : Round} {fixed vs ws : List (Val sorts)} {n : Nat} (h : roundGoes p round fixed vs = some (.left ws)) : roundsGo p round fixed (n + 1) vs = some ws :=
  roundsOf_left (M := Page.M p) h

theorem roundsGo_again {round : Round} {fixed vs ws : List (Val sorts)} {n : Nat} (h : roundGoes p round fixed vs = some (.again ws)) : roundsGo p round fixed (n + 1) vs = roundsGo p round fixed n ws :=
  roundsOf_again (M := Page.M p) h

/-- What a loop gives for the values at its beginning, when those that it changes are so many. -/
theorem rounds_gives {round : Round} {vs fixed ws : List (Val sorts)} {n reads : Nat} {F : Filling sorts} (size : (standing F vs).length = reads)
    (h : roundsGo p round (standing F fixed) n (standing F vs) = some ws) (j : Nat) : Op.value (M := Page.M p) (.rounds round reads j) ((vs ++ fixed).map F.val) = ws[j]? := by
  have e : standing F (vs ++ fixed) = standing F vs ++ standing F fixed := List.map_append
  have take : (standing F (vs ++ fixed)).take reads = standing F vs := by rw [e, ← size]; exact List.take_left
  have drop : (standing F (vs ++ fixed)).drop reads = standing F fixed := by rw [e, ← size]; exact List.drop_left
  exact Op.rounds_value (M := Page.M p) (n := n) ((congr (congrArg (fun (f t : List (Val sorts)) => roundsGo p round f n t) drop) take).trans h)

/-- The unknowns of a round are the values that were made for them, one after the other. -/
theorem values_are {us : List (Nat × Shape)} {ys : List (Val sorts)} {F₂ : Filling sorts} (length : ys.length = us.length)
    (are : ∀ (i : Nat) (u : Nat × Shape) (y : Val sorts), us[i]? = some u → ys[i]? = some y → F₂.val (standsAt u) = y) (n : Nat) : standing F₂ ((us.take n).map standsAt) = ys.take n := by
  unfold standing
  refine List.ext_getElem? fun i => ?_
  rw [List.map_map, List.getElem?_map, List.getElem?_take, List.getElem?_take]
  split
  · cases hu : us[i]? with
    | none =>
      have : ys[i]? = none := List.getElem?_eq_none_iff.2 (by have := List.getElem?_eq_none_iff.1 hu; omega)
      rw [this]; rfl
    | some u =>
      have lt := (List.getElem?_eq_some_iff.1 hu).1
      have hy : ys[i]? = some (ys[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
      rw [hy]; exact congrArg some (are i u _ hu hy)
  · rfl

/-- The tree of each state gives the one round, or no run comes to any of its leaves. -/
theorem round_walks {round : Round} (h : l.round? p P a K k = some round) {i : Nat} {values : List (Spot × Val sorts)} {t : RoundTree} (hs : l.states[i]? = some values) (ht : l.rounds[i]? = some t) :
    ∃ r, walk p P l (numbered k l.shapes) a K (l.names (numbered k l.shapes)) t (l.known p K k) (k + l.shapes.length) (a.placed values) = some r ∧ ∀ r', r = some r' → r' = round := by
  unfold Loop.round? at h
  simp only at h
  split at h
  case h_2 => cases h
  next r _ =>
  split at h
  case h_2 => cases h
  next hall =>
  cases h
  have mem : (values, t) ∈ l.states.zip l.rounds := List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.2 ⟨hs, ht⟩)
  have := List.all_eq_true.1 hall _ (List.mem_map_of_mem mem)
  rcases Bool.or_eq_true_iff.1 this with h | h
  · exact ⟨_, of_decide_eq_true h, fun _ e => by cases e; rfl⟩
  · exact ⟨_, of_decide_eq_true h, nofun⟩

/-- spec 028 DEC-5: the real run comes to the beginning of the last round of the loop, which leaves it. The values that the rounds read are then what the loop gives, by the `Round` that was read
off the trees. -/
theorem Loop.leaves_sound (right : ∀ s ∈ (Summary.all : List (Summary (Page.M p))), s.Right P) (h₀ : Answers.At (p := p) K k a F d) (w₀ : Whole p K a) (small : a.store.size ≤ firstUnknown)
    (hold : ∀ l ∈ facts, 0 ≤ Linear.value (M := Page.M p) F l) (fits : l.fits p a K k facts = true) {round : Round} (hr : l.round? p P a K k = some round) :
    ∃ (i : Nat) (values : List (Spot × Val sorts)) (t : RoundTree) (d' : Config (Page.M p) (hostOps (Page.M p))) (F₁ : Filling sorts),
      l.states[i]? = some values ∧ l.rounds[i]? = some t ∧ t.leaves = true ∧ Comes P (hostOps (Page.M p)) d d' ∧ l.At p K k a F values F₁ d' ∧
        (∀ (j : Nat) (u : Nat × Shape), (numbered k l.shapes)[j]? = some u → j < l.reads →
          Op.value (M := Page.M p) (.rounds round l.reads j) ((l.first.values.take l.reads ++ l.fixed).map F.val) = some (F₁.val (standsAt u))) ∧
        Round.goes (M := Page.M p) round (((((numbered k l.shapes).take l.reads).map standsAt) ++ l.fixed).map F₁.val) = some (.left ((((numbered k l.shapes).take l.reads).map standsAt).map F₁.val)) := by
  obtain ⟨us, hu⟩ : ∃ us, us = numbered k l.shapes := ⟨_, rfl⟩
  unfold Loop.fits at fits
  rw [← hu] at fits
  simp only [Bool.and_eq_true, Nat.beq_eq] at fits
  obtain ⟨⟨⟨⟨⟨⟨⟨new, len⟩, wholes⟩, few⟩, sums⟩, settled⟩, fixed⟩, first⟩ := fits
  have sums : ∀ f ∈ l.facts, sumKnown p (l.known p K k) f = true := fun f hf => List.all_eq_true.1 sums f hf
  have less : K.Less (l.known p K k) := by rw [show l.known p K k = Knowledge.opening (M := Page.M p) K us by rw [hu]]; exact opening_less us
  have wholes : ∀ values ∈ l.states, Whole p (l.known p K k) (a.placed values) := fun values hv => (whole_spec w₀.store less (List.all_eq_true.1 wholes values hv)).1
  have knows := known_knows (p := p) hu new sums settled
  -- what never changes is what it was before the loop
  have fixedIs {F₁ : Filling sorts} (old : Old K F F₁) : standing F₁ l.fixed = standing F l.fixed := List.map_congr_left fun v hv =>
    shapeOf_val (M := Page.M p) (F := F₁) (G := F) old.unknown (fun r hr => by rw [old.unknown r hr]; exact h₀.knows.unknown_ne r hr) old.marks (List.all_eq_true.1 fixed v hv)
  have all (n : Nat) : ∀ (i : Nat) (values : List (Spot × Val sorts)) (F₁ : Filling sorts) (d₁ : Config (Page.M p) (hostOps (Page.M p))), l.states[i]? = some values → l.At p K k a F values F₁ d₁ →
      (match l.facts with | f :: _ => (Linear.value (M := Page.M p) F₁ f).toNat | [] => 0) = n →
      ∃ (m i' : Nat) (values' : List (Spot × Val sorts)) (t : RoundTree) (d' : Config (Page.M p) (hostOps (Page.M p))) (F₂ : Filling sorts),
        l.states[i']? = some values' ∧ l.rounds[i']? = some t ∧ t.leaves = true ∧ Comes P (hostOps (Page.M p)) d₁ d' ∧ l.At p K k a F values' F₂ d' ∧
          roundsGo p round (standing F l.fixed) m (standing F₁ ((us.take l.reads).map standsAt)) = some (standing F₂ ((us.take l.reads).map standsAt)) ∧
          Round.goes (M := Page.M p) round (standing F₂ ((us.take l.reads).map standsAt ++ l.fixed)) = some (.left (standing F₂ ((us.take l.reads).map standsAt))) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i values F₁ d₁ hs h hn
      have lt := (List.getElem?_eq_some_iff.1 hs).1
      obtain ⟨t, ht⟩ : ∃ t, l.rounds[i]? = some t := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨r, hr', is⟩ := round_walks hr hs ht
      rw [← hu] at hr'
      obtain ⟨r', went, e, goes, to, out⟩ := walk_sound right hu h₀ w₀ small new wholes sums t hr' (h.walks settled) knows .here
      obtain rfl := is r' e
      have goes' : roundGoes p r' (standing F l.fixed) (standing F₁ ((us.take l.reads).map standsAt)) = some went := by
        rw [← fixedIs h.old]; exact (congrArg (Round.goes (M := Page.M p) r') (List.map_append (f := F₁.val)).symm).trans goes
      cases to with
      | left =>
        exact ⟨1, i, values, t, d₁, F₁, hs, ht, out _ rfl, .here, h, roundsGo_left goes', goes⟩
      | @again ys values₂ F₂ d₂ hd mem next length are less =>
        obtain ⟨i₂, hi₂⟩ := List.mem_iff_getElem?.1 mem
        have smaller : (match l.facts with | f :: _ => (Linear.value (M := Page.M p) F₂ f).toNat | [] => 0) < n := by
          have hold₂ := next.facts
          cases hf : l.facts with
          | nil => rw [hf] at less; cases less
          | cons f fs =>
            rw [hf] at less hn hold₂
            have := hold₂ f List.mem_cons_self
            have less : Linear.value (M := Page.M p) F₂ f < Linear.value (M := Page.M p) F₁ f := less
            have hn : (Linear.value (M := Page.M p) F₁ f).toNat = n := hn
            show (Linear.value (M := Page.M p) F₂ f).toNat < n
            omega
        obtain ⟨m, i', values', t', d', F₃, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := ih _ smaller i₂ _ _ _ hi₂ next rfl
        refine ⟨m + 1, i', values', t', d', F₃, h₁, h₂, h₃, hd.trans h₄, h₅, ?_, h₇⟩
        rw [values_are length are] at h₆
        exact (roundsGo_again goes').trans h₆
  -- the first beginning
  obtain ⟨values, hv⟩ : ∃ values, l.states[l.first.state]? = some values := by
    unfold Loop.begins at first
    split at first
    · next values hv => exact ⟨values, hv⟩
    · cases first
  obtain ⟨F₁, begins_, length, are, -⟩ := begins_at hu h₀ w₀ small new h₀ ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩ hold first hv (wholes values (List.mem_of_getElem? hv)) sums
  obtain ⟨m, i', values', t, d', F₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := all _ _ _ _ _ hv begins_ rfl
  refine ⟨i', values', t, d', F₂, h₁, h₂, h₃, h₄, h₅, fun j u hj lt => ?_, by rw [← hu]; exact h₇⟩
  rw [← hu] at hj
  have firsts : standing F₁ ((us.take l.reads).map standsAt) = standing F (l.first.values.take l.reads) := by
    rw [values_are (ys := standing F l.first.values) ((List.length_map ..).trans length) (fun i u y hi hy => by
      unfold standing at hy
      rw [List.getElem?_map] at hy
      obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 hy
      exact are i u y' hi hy')]
    exact (List.map_take ..).symm
  rw [firsts] at h₆
  have size : (standing F (l.first.values.take l.reads)).length = l.reads := by
    have few := Nat.ble_eq.mp few
    unfold standing
    rw [List.length_map, List.length_take, length, hu, numbered_length]; omega
  exact (rounds_gives size h₆ j).trans (by
    unfold standing
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_take, ite_eq_left lt, hj]; rfl)

end

end

end Facts.Answers
