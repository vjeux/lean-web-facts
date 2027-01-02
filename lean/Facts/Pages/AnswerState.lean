import Facts.JsonRead
import Facts.Stretch
import Facts.Pages.AnswerHost

/-!
# Where a page with unknown answers is

`Small` is a run with unknowns at a place, and `At` says that the real page is there, too, with these values in the place of the unknowns. It stays so with a term for the
value of an operation (`At.also`), with the answer to a question (`At.assume`), and past a call of `JSON.parse` with a text that nobody knows (`At.parse`, spec 027 FR5).
-/

namespace Facts.Answers

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

section
variable {M : Model} [DecidableEq (Value M)] {K : Knowledge M.toSorts} {F : Filling M.toSorts}

omit [DecidableEq (Value M)] in
/-- A term that comes after all cells and all other unknowns changes nothing of them. -/
theorem also_agree {t : Term M.toSorts} {n : Nat} (new : t.isNew K = true) (below : ∀ r : Nat, (K.shape r).isSome = true → r < t.ref) (size : n ≤ t.ref) : Agree K n F (F.also t) := by
  refine { addr := fun _ _ => rfl, sym := fun r hr => ?_, marks := fun r hr => ?_ }
  · have hu : (F.also t).unknown r = F.unknown r := ite_eq_right fun c => by
      have e : (r : Nat) = t.ref := c.1
      rcases hr with hr | hr
      · have := below r hr; omega
      · omega
    cases hv : F.unknown r with
    | some w => rw [F.val_sym_unknown hv, (F.also t).val_sym_unknown (hu.trans hv)]
    | none => rw [F.val_sym hv, (F.also t).val_sym (hu.trans hv)]; rfl
  · show F.marks r = if r = t.ref ∧ t.shape.isMarked = true then t.thing F else F.marks r
    rw [ite_eq_right]
    rintro ⟨rfl, hm⟩
    unfold Term.isNew at new
    cases hs : t.shape with
    | integer l m =>
      rw [hs] at new
      have new : (!(K.marks t.ref).isKnown) = true := new
      cases hk : K.marks t.ref with
      | unused => rw [hk] at hr; cases hr
      | anything => rw [hk] at hr; exact absurd (show t.ref < n from Nat.blt_eq.mp hr) (Nat.not_lt.2 size)
      | integer => rw [hk] at new; cases new
    | hidden => rw [hs] at new; cases new
    | number | whole | string | any => rw [hs] at hm; cases hm

end

/-- The numbers of the unknowns begin here: no store has as many cells. -/
def firstUnknown : Nat := 2 ^ 42

/-- A run with unknowns, without its host's operations. -/
structure Small where
  frames : List (Frame sorts)
  context : List Ref
  agent : Ref
  store : EcmaEngine.Store
  log : List (Said sorts)
  jobs : Jobs sorts

section
variable {p : EcmaEngine.Profile}

/-- As something that can run, where `text` is the Symbol for the next answer. -/
def Small.conf (a : Small) (K : Knowledge sorts) (text : Ref) : Config (Page.M p) (unknownHost (Page.M p) K) :=
  ⟨a.frames, a.context, a.agent, a.store, { log := a.log, jobs := a.jobs, text }, 0⟩

def ofConf {K : Knowledge sorts} (c : Config (Page.M p) (unknownHost (Page.M p) K)) : Small := ⟨c.frames, c.context, c.agent, c.store, c.host.log, c.host.jobs⟩

/-- Whether no address leads out of it, when none leads out of an earlier store. -/
def Small.whole (a : Small) (K : Knowledge sorts) (seen : EcmaEngine.Store) : Bool :=
  withinSince K seen a.store && a.frames.all (K.withinFrame a.store.size) && a.context.all (fun r => Nat.blt r a.store.size) && Nat.blt a.agent a.store.size &&
    K.withinJobs a.store.size a.jobs && a.log.all (K.withinSaid (M := Page.M p) a.store.size)

/-- What is right between two nodes of a plan: the page is the run with unknowns, with these values in their place. The numbers from `k` on are free. -/
structure At (K : Knowledge sorts) (k : Nat) (a : Small) (F : Filling sorts) (d : Config (Page.M p) (hostOps (Page.M p))) : Prop where
  knows : Filling.Knows (M := Page.M p) F K
  closed : Knowledge.Closed (M := Page.M p) K
  plain : Plain F a.store.size
  below : ∀ r : Nat, (K.shape r).isSome = true → r < k
  above : ∀ r : Nat, (K.shape r).isSome = true → firstUnknown ≤ r
  begins : firstUnknown ≤ k
  marks : ∀ r : Nat, K.marks r = .anything ∨ ((K.marks r).isKnown = true ∧ firstUnknown ≤ r)
  frames : d.frames = a.frames.map F.frame
  context : d.context = a.context.map F.addr
  agent : d.agent = F.addr a.agent
  store : Filled F a.store d.store
  host : Logged d.host.ledger d.steps (a.log.map (Said.entry (M := Page.M p) F.unknown))
  jobs : Jobs.Are (M := Page.M p) F a.jobs d.host
  idle : Idle d.host

variable {K : Knowledge sorts} {k : Nat} {a : Small} {F G : Filling sorts} {d : Config (Page.M p) (hostOps (Page.M p))} {seen : EcmaEngine.Store}

theorem At.under (h : At (p := p) K k a F d) (text : Ref) : Under (M := Page.M p) F (Filled F) (HostUnder (M := Page.M p) F) (a.conf (p := p) K text) d :=
  ⟨h.frames, h.context, h.agent, h.store, ⟨h.host, h.jobs, h.idle⟩⟩

/-- Where a run with unknowns comes to. -/
theorem At.of_under {c : Config (Page.M p) (unknownHost (Page.M p) K)} (hK : Filling.Knows (M := Page.M p) G K) (closed : Knowledge.Closed (M := Page.M p) K)
    (plain : Plain G c.store.size) (below : ∀ r : Nat, (K.shape r).isSome = true → r < k) (above : ∀ r : Nat, (K.shape r).isSome = true → firstUnknown ≤ r) (begins : firstUnknown ≤ k)
    (marks : ∀ r : Nat, K.marks r = .anything ∨ ((K.marks r).isKnown = true ∧ firstUnknown ≤ r)) (hu : Under (M := Page.M p) G (Filled G) (HostUnder (M := Page.M p) G) c d) : At (p := p) K k (ofConf c) G d :=
  ⟨hK, closed, plain, below, above, begins, marks, hu.frames, hu.context, hu.agent, hu.store, hu.host.logged, hu.host.jobs, hu.host.idle⟩

/-- No address leads out of it. -/
structure Whole (p : EcmaEngine.Profile) (K : Knowledge sorts) (a : Small) : Prop where
  store : withinStore K a.store.size a.store = true
  frames : a.frames.all (K.withinFrame a.store.size) = true
  context : a.context.all (fun r => Nat.blt r a.store.size) = true
  agent : a.agent < a.store.size
  jobs : K.withinJobs a.store.size a.jobs = true
  log : a.log.all (K.withinSaid (M := Page.M p) a.store.size) = true

theorem whole_spec {K' : Knowledge sorts} (hs : withinStore K seen.size seen = true) (hK : K.Less K') (h : a.whole (p := p) K' seen = true) : Whole p K' a ∧ seen.size ≤ a.store.size := by
  simp only [Small.whole, Bool.and_eq_true] at h
  exact ⟨⟨withinSince_sound hs hK h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, Nat.blt_eq.mp h.1.1.2, h.1.2, h.2⟩, withinSince_size h.1.1.1.1.1⟩

/-- What is printed is the same text under another filling that says the same of it. -/
theorem log_agree {log : List (Said sorts)} {n : Nat} (hA : Agree K n F G) (h : log.all (K.withinSaid (M := Page.M p) n) = true) :
    log.map (Said.entry (M := Page.M p) F.unknown) = log.map (Said.entry (M := Page.M p) G.unknown) :=
  List.map_congr_left fun s hs => entry_agree (M := Page.M p) hA (List.all_eq_true.1 h s hs)

/-- The same under another filling that says the same of it. -/
theorem At.agree (h : At (p := p) K k a F d) (hw : Whole p K a) (hA : Agree K a.store.size F G) {K' : Knowledge sorts} {k' : Nat}
    (hK : Filling.Knows (M := Page.M p) G K') (closed : Knowledge.Closed (M := Page.M p) K') (plain : Plain G a.store.size)
    (below : ∀ r : Nat, (K'.shape r).isSome = true → r < k') (above : ∀ r : Nat, (K'.shape r).isSome = true → firstUnknown ≤ r) (begins : firstUnknown ≤ k')
    (marks : ∀ r : Nat, K'.marks r = .anything ∨ ((K'.marks r).isKnown = true ∧ firstUnknown ≤ r)) (filled : Filled G a.store d.store) : At (p := p) K' k' a G d := by
  exact ⟨hK, closed, plain, below, above, begins, marks, h.frames.trans (hA.frames hw.frames), h.context.trans (context_agree hA hw.context), h.agent.trans (hA.addr _ hw.agent), filled, log_agree (p := p) hA hw.log ▸ h.host, h.jobs.agree hA hw.jobs, h.idle⟩

/-! ## What is known grows -/

theorem withinStore_less {K K' : Knowledge sorts} {σ : EcmaEngine.Store} (hK : K.Less K') (h : withinStore K σ.size σ = true) : withinStore K' σ.size σ = true := by
  refine List.all_eq_true.2 fun r hr => ?_
  have := List.all_eq_true.1 h r hr
  revert this
  cases σ.cell? r with
  | none => exact id
  | some c => exact withinCell_mono hK (Nat.le_refl _)

theorem withinSaid_less {K K' : Knowledge sorts} (hK : K.Less K') {n : Nat} {s : Said sorts} (h : K.withinSaid (M := Page.M p) n s = true) : K'.withinSaid (M := Page.M p) n s = true := by
  cases s with
  | known => rfl
  | printed => exact Knowledge.within_mono hK (Nat.le_refl _) h

theorem Whole.less {K K' : Knowledge sorts} (hK : K.Less K') (h : Whole p K a) : Whole p K' a :=
  ⟨withinStore_less hK h.store, List.all_eq_true.2 fun f hf => Knowledge.withinFrame_mono hK (Nat.le_refl _) (List.all_eq_true.1 h.frames f hf), h.context, h.agent, Knowledge.withinJobs_mono hK (Nat.le_refl _) h.jobs,
    List.all_eq_true.2 fun s hs => withinSaid_less (p := p) hK (List.all_eq_true.1 h.log s hs)⟩

theorem more_less (K : Knowledge sorts) (n k : Nat) (cells : List Open) (shapes : List Shape) : K.Less (K.more n k cells shapes) := by
  refine ⟨fun r h => ?_, fun _ _ h => h⟩
  show ((atFrom k shapes r).or (K.shape r)).isSome = true
  cases atFrom k shapes r with
  | none => exact h
  | some => rfl

theorem more_below {n : Nat} {cells : List Open} {shapes : List Shape} (h : ∀ r : Nat, (K.shape r).isSome = true → r < k) (r : Nat) (hr : ((K.more n k cells shapes).shape r).isSome = true) :
    r < k + shapes.length := by
  have hr : ((atFrom k shapes r).or (K.shape r)).isSome = true := hr
  cases hs : atFrom k shapes r with
  | none => rw [hs] at hr; have := h r hr; omega
  | some s => obtain ⟨i, rfl, hi⟩ := atFrom_some hs; have := (List.getElem?_eq_some_iff.1 hi).1; omega

theorem more_above {n : Nat} {cells : List Open} {shapes : List Shape} (h : ∀ r : Nat, (K.shape r).isSome = true → firstUnknown ≤ r) (hk : firstUnknown ≤ k) (r : Nat)
    (hr : ((K.more n k cells shapes).shape r).isSome = true) : firstUnknown ≤ r := by
  have hr : ((atFrom k shapes r).or (K.shape r)).isSome = true := hr
  cases hs : atFrom k shapes r with
  | none => rw [hs] at hr; exact h r hr
  | some s => obtain ⟨i, rfl, _⟩ := atFrom_some hs; exact Nat.le_trans hk (Nat.le_add_right _ _)

theorem also_less (K : Knowledge sorts) (t : Term sorts) : K.Less (Knowledge.also (M := Page.M p) K t) := by
  refine ⟨fun r h => ?_, fun n r h => ?_⟩
  · show (if (r : Nat) = t.ref ∧ t.shape.isMarked = false then some t.shape else K.shape r).isSome = true
    split
    · rfl
    · exact h
  · show (if (r : Nat) = t.ref then t.shape.ofMark (K.marks r) else K.marks r).isIn n r = true
    split
    · cases t.shape <;> first | exact h | rfl
    · exact h

theorem assume_less (K : Knowledge sorts) (op : Op) (args : List (Val sorts)) (b : Bool) : K.Less (Knowledge.assume (M := Page.M p) K op args b) := ⟨fun _ h => h, fun _ _ h => h⟩

/-! ## Terms and questions -/

/-- With a term for the value of an operation. -/
theorem At.also (h : At (p := p) K k a F d) (hw : Whole p K a) {t : Term sorts} (ht : Term.fits (M := Page.M p) K t = true) (hk : t.ref = k)
    (size : a.store.size ≤ k) : At (p := p) (Knowledge.also (M := Page.M p) K t) (k + 1) a (Filling.also (M := Page.M p) F t) d ∧
      Later K (Knowledge.also (M := Page.M p) K t) F (Filling.also (M := Page.M p) F t) := by
  have next := h.knows.also h.closed ht
  have hA : Agree K a.store.size F (Filling.also (M := Page.M p) F t) := also_agree (M := Page.M p) (Bool.and_eq_true_iff.1 ht).1 (by rw [hk]; exact h.below) (by rw [hk]; exact size)
  refine ⟨?_, .of_agree (also_less K t) hA⟩
  refine h.agree hw hA next.1 next.2 ⟨rfl, h.plain.shared, h.plain.stays, h.plain.secret, h.plain.unsaid⟩ (fun r hr => ?_) (fun r hr => ?_) (Nat.le_succ_of_le h.begins) (fun r => ?_) ?_
  · have hr : (if (r : Nat) = t.ref ∧ t.shape.isMarked = false then some t.shape else K.shape r).isSome = true := hr
    split at hr
    · next c => have e : (r : Nat) = k := c.1.trans hk; omega
    · have := h.below r hr; omega
  · have hr : (if (r : Nat) = t.ref ∧ t.shape.isMarked = false then some t.shape else K.shape r).isSome = true := hr
    split at hr
    · next c => rw [c.1.trans hk]; exact h.begins
    · exact h.above r hr
  · show (if (r : Nat) = t.ref then t.shape.ofMark (K.marks r) else K.marks r) = _ ∨ (if (r : Nat) = t.ref then t.shape.ofMark (K.marks r) else K.marks r).isKnown = true ∧ _
    split
    · next e => cases t.shape <;> first | exact h.marks r | exact .inr ⟨rfl, by rw [e, hk]; exact h.begins⟩
    · exact h.marks r
  · exact h.store.agree hA rfl (fun r hr => hr) (fun _ => by show F.fixed _ = false; exact h.plain.fixed _) hw.store

/-- With the answer to a question. -/
theorem At.answers (h : At (p := p) K k a F d) {op : Op} {args : List (Val sorts)} {ss : List Shape} (hs : Knowledge.shapesOf (M := Page.M p) K args = some ss) (hq : op.asks ss = true) :
    ∃ b, Op.value (M := Page.M p) op (args.map F.val) = some (.bool b) ∧ At (Knowledge.assume (M := Page.M p) K op args b) k a F d := by
  obtain ⟨b, hb⟩ := Op.asks_sound (shapesOf_have h.knows hs) hq
  obtain ⟨h₁, h₂⟩ := h.knows.assume h.plain.both h.closed (by rw [hs]; rfl) hb
  exact ⟨b, hb, h₁, h₂, h.plain, h.below, h.above, h.begins, h.marks, h.frames, h.context, h.agent, h.store, h.host, h.jobs, h.idle⟩

theorem At.assume (h : At (p := p) K k a F d) {op : Op} {args : List (Val sorts)} {ss : List Shape} (hs : Knowledge.shapesOf (M := Page.M p) K args = some ss) (hq : op.asks ss = true) :
    ∃ b, At (Knowledge.assume (M := Page.M p) K op args b) k a F d := let ⟨b, _, h⟩ := h.answers hs hq; ⟨b, h⟩


/-! ## Where `JSON.parse` reads a text that nobody knows -/

/-- Whether the next step calls ParseJSON. -/
def callsParse (P : Machine.Program) {K : Knowledge sorts} (c : Config (Page.M p) (unknownHost (Page.M p) K)) : Bool :=
  match c.frames with
  | .alg a pc _ _ :: _ => match fetch P a pc with
    | some ⟨_, .call _ (.alg b) _⟩ => Nat.beq b n%"ParseJSON"
    | _ => false
  | _ => false

/-- A call of ParseJSON with a text that nobody knows: where it is, to which local its result goes, the Symbol of the text, and where the prototypes are that new objects
get. -/
structure Call where
  alg : AlgId
  pc : Nat
  locals : Array (Val sorts)
  dst : Nat
  below : List (Frame sorts)
  result : Nat
  text : Ref
  protos : Base
  error : Ref

/-- Where an intrinsic object of the running realm is. -/
def protoOf (p : EcmaEngine.Profile) (a : Small) (name : Name) : Option Ref :=
  match Prim.intrinsic (M := Page.M p) ⟨{ parser := ⟨fun _ _ _ _ => .error .limit⟩ }, [], a.context, 0⟩ name a.store with
  | some (.obj r) => some r
  | _ => none

/-- The call of ParseJSON that comes next. Its argument is a local that has the Symbol of an unknown text, with room for three code units more. -/
def callOf (p : EcmaEngine.Profile) (P : Machine.Program) (K : Knowledge sorts) (a : Small) : Option Call :=
  match a.frames with
  | .alg f pc L dst :: fs => match fetch P f pc with
    | some ⟨_, .call d (.alg b) [.var x]⟩ => match local? L x, protoOf p a n%"Object.prototype", protoOf p a n%"Array.prototype", protoOf p a n%"SyntaxError.prototype" with
      | .sym r, some o, some q, some e => match K.shape r with
        | some (.string m) => match Nat.beq b n%"ParseJSON" && Nat.ble (m + 3) (Page.M p).limits.stringLength && Nat.blt o a.store.size && Nat.blt q a.store.size && Nat.blt e a.store.size with
          | true => some ⟨f, pc, L, dst, fs, d, r, { object := o, array := q, most := m }, e⟩
          | false => none
        | _ => none
      | _, _, _, _ => none
    | _ => none
  | _ => none

/-- The run after the call, with this result and some more cells. -/
def Call.after (c : Call) (a : Small) (v : Val sorts) (cells : List Open) : Small :=
  { a with frames := .alg c.alg (c.pc + 1) (setLocal c.locals c.result v) c.dst :: c.below, store := grown a.store (cells.map (·.cell)) }

theorem callOf_spec {P : Machine.Program} {c : Call} (h : callOf p P K a = some c) :
    a.frames = .alg c.alg c.pc c.locals c.dst :: c.below ∧ (∃ path x, fetch P c.alg c.pc = some ⟨path, .call c.result (.alg n%"ParseJSON") [.var x]⟩ ∧ local? c.locals x = .sym c.text) ∧
      K.shape c.text = some (.string c.protos.most) ∧ c.protos.most + 3 ≤ (Page.M p).limits.stringLength ∧ protoOf p a n%"Object.prototype" = some c.protos.object ∧
      protoOf p a n%"Array.prototype" = some c.protos.array ∧ protoOf p a n%"SyntaxError.prototype" = some c.error ∧ c.protos.object < a.store.size ∧ c.protos.array < a.store.size ∧
      c.error < a.store.size := by
  unfold callOf at h
  split at h
  case h_2 => cases h
  next f pc L dst fs hf =>
  split at h
  case h_2 => cases h
  next path d b x hl =>
  split at h
  case h_2 => cases h
  next r o q e hx ho hq he =>
  split at h
  case h_2 => cases h
  next m hm =>
  split at h
  case h_2 => cases h
  next hb =>
  cases h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hb
  obtain ⟨⟨⟨⟨rfl, h₁⟩, h₂⟩, h₃⟩, h₄⟩ := hb
  exact ⟨hf, ⟨path, x, hl, hx⟩, hm, h₁, ho, hq, he, h₂, h₃, h₄⟩

/-- An intrinsic object of the real run is where the filling says. -/
theorem protoOf_filled (h : At (p := p) K k a F d) {name : Name} {r : Ref} (hr : protoOf p a name = some r) (hn : ∀ x, F.hidden x name = false) :
    protoIs (p := p) (answers := Intl.Zones.answers p) d.context d.store name (F.addr r) := by
  unfold protoOf at hr
  split at hr
  case h_2 => cases hr
  next r' hp =>
  cases hr
  have := intrinsic_some (M := Page.M p) (Exact.fills p (Intl.Zones.answers p) F) h.store (E := ⟨{ parser := ⟨fun _ _ _ _ => .error .limit⟩ }, [], a.context, 0⟩) hn hp
  unfold protoIs
  rw [h.context]
  exact this

/-- Where the prototypes are, and the Symbols for the unknowns of a form: those that stand for what is at their places already, if the text was read before. -/
def Call.base (c : Call) (known : Leaves) (k : Nat) (f : Answer) : Base := { c.protos with sym := symOf known k f }

/-- What was known at which places. -/
def knownOf (before : Option Reading) : Leaves := match before with
  | some r => r.known
  | none => []

/-- What was known of a text is right of the value that it is. -/
theorem before_value {read : Text → Option Json.Value} {before : Option Reading} {text : Ref} {t : Text} {v : Json.Value} (hb : ∀ r, before = some r → r.text = text ∧ r.Is read K F)
    (value : F.val (.sym text) = .str t) (hr : read t = some v) :
    (∀ r, before = some r → r.form.isSome = true) ∧ (∀ r f, before = some r → r.form = some f → Has f v) ∧ (knownOf before).Is K F v := by
  cases before with
  | none => exact ⟨nofun, nofun, fun _ h => absurd h List.not_mem_nil⟩
  | some r =>
    obtain ⟨rfl, _, s, e, h⟩ := hb r rfl
    obtain rfl : t = s := by rw [value] at e; exact Val.str.inj e
    cases hf : r.form with
    | none => rw [hf] at h; rw [hr] at h; cases h
    | some f =>
      rw [hf] at h
      obtain ⟨v', hv', hh, known⟩ := h
      obtain rfl : v = v' := Option.some.inj (hr.symm.trans hv')
      exact ⟨fun r' e => by cases e; rw [hf]; rfl, fun r' f' e e' => by cases e; rw [hf] at e'; cases e'; exact hh, known⟩

/-- And of a text that is no JSON. -/
theorem before_none {read : Text → Option Json.Value} {before : Option Reading} {text : Ref} {t : Text} (hb : ∀ r, before = some r → r.text = text ∧ r.Is read K F)
    (value : F.val (.sym text) = .str t) (hr : read t = none) : ∀ r, before = some r → r.form = none := by
  intro r hbr
  obtain ⟨rfl, _, s, e, h⟩ := hb r hbr
  obtain rfl : t = s := by rw [value] at e; exact Val.str.inj e
  cases hf : r.form with
  | none => rfl
  | some f =>
    rw [hf] at h
    obtain ⟨_, hv, _⟩ := h
    rw [hr] at hv; cases hv

/-- spec 027 FR5: the real run gets past the call, and is then where the run with unknowns is after the error, or after one of the forms. Where the text was read before,
it is the error again, or a form of the same value, with the same Symbols for what is in it. Afterwards that is what is known of the text. -/
theorem At.parse {P : Machine.Program} {read : Text → Option Json.Value} (h : At (p := p) K k a F d) (hw : Whole p K a) (size : a.store.size ≤ k) (hm : K.marks a.store.size = .anything)
    (json : ParsesAs (p := p) (answers := Intl.Zones.answers p) read P (hostOps (Page.M p))) {c : Call} (hc : callOf p P K a = some c) {before : Option Reading}
    (hb : ∀ r, before = some r → r.text = c.text ∧ r.Is read K F) (fs : List Answer)
    (covers : ∀ v : Json.Value, (∀ r, before = some r → r.form.isSome = true) → (∀ r f, before = some r → r.form = some f → Has f v) → ∃ f ∈ fs, f.isPlain = true ∧ Has f v) :
    ∃ d' G, Comes P (hostOps (Page.M p)) d d' ∧ Agree K a.store.size F G ∧
      (((∀ r, before = some r → r.form = none) ∧
          At (p := p) (K.more a.store.size k (errorCells c.error a.store.size) []) k (c.after a (.throw (.obj a.store.size)) (errorCells c.error a.store.size)) G d' ∧
          Reading.Is read (K.more a.store.size k (errorCells c.error a.store.size) []) G { text := c.text, form := none }) ∨
        ∃ f ∈ fs, let B := c.base (knownOf before) k f
          let s := Json.small B (a.store.size + 1) k f
          At (p := p) (K.more a.store.size k (valueCells B a.store.size k f) s.shapes) (k + s.shapes.length) (c.after a (.normal (.record a.store.size)) (valueCells B a.store.size k f)) G d' ∧
          (readAs c.text (knownOf before) k f).Is read (K.more a.store.size k (valueCells B a.store.size k f) s.shapes) G) := by
  obtain ⟨hf, ⟨path, x, hl, hx⟩, hshape, room, ho, hq, he, lo, lq, le⟩ := callOf_spec hc
  -- the text that the real run has there
  obtain ⟨⟨w, _⟩, hu, hh⟩ := h.knows.has c.text _ hshape
  obtain ⟨t, rfl, ht⟩ : ∃ t, w = .str t ∧ t.length ≤ c.protos.most := by
    revert hh; intro hh; cases hh with | string t ht => exact ⟨t, rfl, ht⟩
  have value : F.val (.sym c.text) = .str t := F.val_sym_unknown hu
  have there : (K.shape c.text).isSome = true := by rw [hshape]; rfl
  obtain ⟨ds, dx, dg, dτ, dh, dk⟩ := d
  obtain ⟨hK, closed, plain, below, above, begins, marks, hframes, hctx, hag, hfill, hhost, hjobs, hidle⟩ := id h
  simp only at hframes hctx hag hfill hhost hjobs hidle
  rw [hf] at hframes
  simp only [List.map_cons, Filling.frame] at hframes
  subst hframes
  obtain ⟨q', hdef, hshort, hbind, hends⟩ := json dx dg dτ t _ _ _ (Nat.le_trans (Nat.add_le_add_right ht 3) room) (protoOf_filled h ho fun _ => F.hidden_plain rfl _)
    (protoOf_filled h hq fun _ => F.hidden_plain rfl _) (protoOf_filled h he fun _ => F.hidden_plain rfl _)
  have arg : Machine.evalArgs (M := Page.M p) ⟨P, c.below.map F.frame, dx, dg⟩ (F.locals c.locals) [.var x] dτ = .ok [.str t] dτ := by
    show prependTo (local? (F.locals c.locals) x) (.ok [] dτ) = _
    have e : local? (F.locals c.locals) x = Val.str t := (F.local?_locals c.locals x).trans ((congrArg F.val hx).trans value)
    exact congrArg (fun v : Val sorts => prependTo (M := Page.M p) v (.ok [] dτ)) e
  have first := goes_to (M := Page.M p) (H := hostOps (Page.M p)) (P := P) (cx := dx) (ag := dg) (σ := dτ) (σ' := dτ) (σ'' := dτ) (dst := c.dst) hl arg rfl rfl hdef hbind (by unfold Proc.known; rw [hshort])
  obtain ⟨j, w, τ', rest, hgrow, gives⟩ := hends c.result c.alg (c.pc + 1) (F.locals c.locals) c.dst (c.below.map F.frame) trivial
  have comes := (comes_of_goes (first.trans rest) dh dk).comes
  have logged {G : Filling sorts} (hA : Agree K a.store.size F G) : Logged dh.ledger (dk + (1 + j)) (a.log.map (Said.entry (M := Page.M p) G.unknown)) :=
    log_agree (p := p) hA hw.log ▸ hhost.later (Nat.le_add_right _ _)
  have hframes := hw.frames
  rw [hf, List.all_cons, Bool.and_eq_true] at hframes
  obtain ⟨hfr, hbelow⟩ := hframes
  -- what the activation and those below it are under the new filling
  have frames {G : Filling sorts} (hA : Agree K a.store.size F G) {v : Val sorts} (hv : G.val v = w) :
      (.alg c.alg (c.pc + 1) (setLocal (F.locals c.locals) c.result w) c.dst :: c.below.map F.frame : List (Frame sorts)) =
        (Frame.alg c.alg (c.pc + 1) (setLocal c.locals c.result v) c.dst :: c.below).map G.frame := by
    have e : F.frame (.alg c.alg c.pc c.locals c.dst) = G.frame (.alg c.alg c.pc c.locals c.dst) := hA.frame hfr
    have e : F.locals c.locals = G.locals c.locals := by injection e
    rw [List.map_cons, hA.frames hbelow, Filling.frame, ← G.setLocal_locals, hv, e]
  have early (r : Nat) (hr : (K.shape r).isSome = true ∨ r < a.store.size) : r < k := hr.elim (below r) fun h => Nat.lt_of_lt_of_le h size
  cases hr : read t with
  | some v =>
    rw [hr] at gives
    obtain ⟨there_, has_, known⟩ := before_value hb value hr
    obtain ⟨f, hfm, hp, hhas⟩ := covers v there_ has_
    cases gives with
    | @value v w' rs r node is record apart new =>
      have ready : Ready (p := p) (answers := Intl.Zones.answers p) F K a.store dτ (c.base (knownOf before) k f) c.error k := ⟨hK, closed, plain, hfill, hw.store, early, hm, lo, lq, le⟩
      obtain ⟨G, after, at_, nb, is_⟩ := value_after ready hgrow (is.more ht) record apart new hp hhas (fun i hi => symOf_own hhas hi) (fun i u hi => symOf_old hhas known hi)
      refine ⟨_, G, comes, after.agree, .inr ⟨f, hfm, ⟨after.knows, after.closed, ?_, fun r hr => more_below below r hr, fun r hr => more_above above begins r hr, Nat.le_trans begins (Nat.le_add_right _ _), marks, ?_, ?_, ?_,
        after.filled, logged after.agree, hjobs.agree after.agree hw.jobs, hidle⟩, ?_⟩⟩
      · show Plain G (grown a.store _).size
        rw [grown_size, List.length_map]; exact after.plain
      · exact frames after.agree (by show Val.normal (.record (G.addr a.store.size)) = _; rw [at_])
      · exact hctx.trans (context_agree after.agree hw.context)
      · exact hag.trans (after.agree.addr _ hw.agent)
      · exact readAs_is ((more_less K _ _ _ _).shape _ there) ((after.agree.sym _ (.inl there)).symm.trans value) hr hhas is_
  | none =>
    rw [hr] at gives
    cases gives with
    | @error e l is ne new =>
      have ready : Ready (p := p) (answers := Intl.Zones.answers p) F K a.store dτ c.protos c.error k := ⟨hK, closed, plain, hfill, hw.store, early, hm, lo, lq, le⟩
      obtain ⟨G, after, at_, nb⟩ := error_after ready hgrow is ne new
      refine ⟨_, G, comes, after.agree, .inl ⟨before_none hb value hr, ⟨after.knows, after.closed, ?_, fun r hr => more_below (shapes := []) below r hr, fun r hr => more_above (shapes := []) above begins r hr, begins, marks, ?_, ?_, ?_,
        after.filled, logged after.agree, hjobs.agree after.agree hw.jobs, hidle⟩, ?_⟩⟩
      · show Plain G (grown a.store _).size
        rw [grown_size, List.length_map]; exact after.plain
      · exact frames after.agree (by show Val.throw (.obj (G.addr a.store.size)) = _; rw [at_])
      · exact hctx.trans (context_agree after.agree hw.context)
      · exact hag.trans (after.agree.addr _ hw.agent)
      · exact ⟨(more_less K _ _ _ _).shape _ there, t, (after.agree.sym _ (.inl there)).symm.trans value, hr⟩

variable {P : Machine.Program}

/-! ## From where a page begins -/

/-- The page's own run up to its first answer, or its end. -/
def comesTo {H : HostOps (Page.M p)} (P : Machine.Program) : (budget : Nat) → Config (Page.M p) H → Option (Config (Page.M p) H)
  | 0, _ => none
  | n + 1, c => match step P H c with
    | .next c => comesTo P n c
    | .needs _ _ => some c
    | .done _ _ => none
    | .stop _ _ => none

theorem comesTo_sound {H : HostOps (Page.M p)} : ∀ {n : Nat} {c w : Config (Page.M p) H}, comesTo P n c = some w → Comes P H c w
  | 0, _, _, h => by cases h
  | n + 1, c, w, h => by
    simp only [comesTo] at h
    split at h
    · next hc => exact .next hc (comesTo_sound h)
    · cases h; exact .here
    · cases h
    · cases h

/-- Nothing is known at the beginning, since nothing is unknown. -/
def nothingYet : Knowledge sorts := Given.ofFree (M := Page.M .v8) []

/-- The page where it is, as a run with unknowns, when nothing but promise jobs waits. -/
def smallOf (d : Config (Page.M p) (hostOps (Page.M p))) : Option Small :=
  match logged? d.host.ledger d.steps with
  | some es => match Facts.idle d.host with
    | true => some ⟨d.frames, d.context, d.agent, d.store, es.map .known, Jobs.of d.host⟩
    | false => none
  | none => none

/-- The cells are where they are, and nothing is unknown. -/
def asItIs : Filling sorts := Filling.allBut (S := sorts) fun _ => none

theorem asItIs_val (v : Val sorts) : asItIs.val v = v := (Filling.silent_val _ _ v).trans (Filling.same_val v)

theorem smallOf_at {d : Config (Page.M p) (hostOps (Page.M p))} {a : Small} (h : smallOf d = some a) : At (p := p) nothingYet firstUnknown a asItIs d ∧ a.store = d.store := by
  unfold smallOf at h
  split at h
  case h_2 => cases h
  next es hl =>
  split at h
  case h_2 => cases h
  next hq =>
  cases h
  have log : (es.map Said.known).map (Said.entry (M := Page.M p) asItIs.unknown) = es := (List.map_map ..).trans (List.map_id' es)
  have frame (f : Frame sorts) : asItIs.frame f = f := by
    cases f with
    | alg f pc L dst =>
      show Frame.alg f pc ⟨L.toList.map asItIs.val⟩ dst = _
      rw [show asItIs.val = fun v => v from funext asItIs_val, List.map_id']
    | resumed => rfl
  have knows : Filling.Knows (M := Page.M p) asItIs nothingYet :=
    { known := fun _ _ => rfl, has := fun _ _ h => (by cases h), made := fun _ _ _ _ h => (by cases h), unsaid := fun _ _ h => (by cases h) }
  have closed : Knowledge.Closed (M := Page.M p) nothingYet := (Given.ofFree_lists (M := Page.M p) []).closed
  have below (r : Nat) (h : (nothingYet.shape r).isSome = true) : r < firstUnknown := Bool.noConfusion h
  have above (r : Nat) (h : (nothingYet.shape r).isSome = true) : firstUnknown ≤ r := Bool.noConfusion h
  have frames : d.frames = List.map asItIs.frame d.frames := ((List.map_congr_left fun f _ => frame f).trans (List.map_id' _)).symm
  have context : d.context = List.map asItIs.addr d.context := (List.map_id' _).symm
  exact ⟨⟨knows, closed, ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩, below, above, Nat.le_refl _, fun _ => .inl rfl, frames, context, rfl, Filled.allBut _ _, log.symm ▸ logged?_spec hl, Jobs.of_are (M := Page.M p) asItIs_val _, idle_spec hq⟩, rfl⟩

/-! ## Where another script begins, when something is known of the answers already -/

/-- What is known of the unknowns, and nothing of a store. -/
def ofUnknowns (K : Knowledge sorts) : Knowledge sorts := { K with unsaid := fun _ => none, shared := none, stays := none, secret := none }

/-- The cells are where they are, and the unknowns that something is known of are the same. -/
def again (K : Knowledge sorts) (F : Filling sorts) : Filling sorts where
  addr := id
  addr_inj e := .inl e
  unknown := F.unknown
  marks r := if (K.marks r).isKnown = true then F.marks r else none

/-- spec 027 FR8: a script begins on its own page, and the unknown answers are those that are known from another script. -/
theorem At.again {a₂ : Small} {d₂ : Config (Page.M p) (hostOps (Page.M p))} (h : At (p := p) K k a F d) (h₂ : smallOf d₂ = some a₂) (hw : Whole p nothingYet a₂)
    (size : a₂.store.size ≤ firstUnknown) : At (p := p) (ofUnknowns K) k a₂ (Answers.again K F) d₂ ∧ Whole p (ofUnknowns K) a₂ := by
  have early {r : Nat} (hr : r < a₂.store.size) : K.shape r = none := by
    cases hs : K.shape r with
    | none => rfl
    | some s => have := h.above r (by rw [hs]; rfl); omega
  have no {r : Nat} (hr : r < a₂.store.size) : (Answers.again K F).unknown r = none := h.knows.known r (early hr)
  have agree : Agree nothingYet a₂.store.size asItIs (Answers.again K F) := by
    refine { addr := fun _ _ => rfl, sym := fun r hr => ?_, marks := fun r hr => ?_ }
    · have hr : r < a₂.store.size := hr.elim (fun h => Bool.noConfusion h) id
      rw [asItIs.val_sym rfl, (Answers.again K F).val_sym (no hr)]; rfl
    · have hr : r < a₂.store.size := Nat.blt_eq.mp hr
      show none = if (K.marks r).isKnown = true then F.marks r else none
      rcases h.marks r with e | ⟨_, le⟩
      · rw [e]; rfl
      · omega
  have same (r : Nat) (hr : (K.marks r).isKnown = true) : F.marks r = (Answers.again K F).marks r := (ite_eq_left hr).symm
  have shape (v : Val sorts) : Knowledge.shapeOf (M := Page.M p) (ofUnknowns K) v = Knowledge.shapeOf (M := Page.M p) K v := by cases v <;> rfl
  have shapes (vs : List (Val sorts)) : Knowledge.shapesOf (M := Page.M p) (ofUnknowns K) vs = Knowledge.shapesOf (M := Page.M p) K vs := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [Knowledge.shapesOf, shape, ih]
  have knows : Filling.Knows (M := Page.M p) (Answers.again K F) (ofUnknowns K) := {
    known := h.knows.known
    has := h.knows.has
    made := fun op vs v w hv' hv => by
      have hc := h.closed op vs v hv'
      rw [← shapesOf_map (M := Page.M p) (F := F) (G := Answers.again K F) (fun _ _ => rfl) h.knows.unknown_ne same hc.1] at hv
      rw [← shapeOf_val (M := Page.M p) (F := F) (G := Answers.again K F) (fun _ _ => rfl) h.knows.unknown_ne same hc.2]
      exact h.knows.made op vs v w hv' hv
    marks := fun r => by
      show (K.marks r).Says (if (K.marks r).isKnown = true then F.marks r else none)
      rcases h.marks r with e | ⟨hk, _⟩
      · rw [e]; trivial
      · rw [ite_eq_left hk]; exact h.knows.marks r }
  have closed : Knowledge.Closed (M := Page.M p) (ofUnknowns K) := fun op vs v hv => by
    have hc := h.closed op vs v hv
    refine ⟨(congrArg Option.isSome (shapes vs)).trans hc.1, ?_⟩
    have : Knowledge.settled (M := Page.M p) (ofUnknowns K) v = Knowledge.settled (M := Page.M p) K v := by cases v <;> rfl
    rw [this]; exact hc.2
  have less : nothingYet.Less (ofUnknowns K) := ⟨fun _ h => Bool.noConfusion h, fun n r hr => by
    show (K.marks r).isIn n r = true
    rcases h.marks r with e | ⟨hk, _⟩
    · rw [e]; exact hr
    · cases hm : K.marks r with
      | unused => rw [hm] at hk; cases hk
      | anything => exact hr
      | integer => rfl⟩
  have at_ := (smallOf_at h₂).1
  refine ⟨at_.agree hw agree knows closed ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩ h.below h.above h.begins h.marks ?_, hw.less less⟩
  exact at_.store.agree agree rfl (fun _ h => h) (fun _ => rfl) hw.store

/-- Each Symbol stands for the same there. -/
theorem later_again (h : At (p := p) K k a F d) : Later K (ofUnknowns K) F (Answers.again K F) := ⟨fun _ h => h, fun r hs => by
  cases hu : F.unknown r with
  | none => exact absurd hu (h.knows.unknown_ne r hs)
  | some w => rw [F.val_sym_unknown hu, (Answers.again K F).val_sym_unknown (r := r) hu], fun _ hr => ⟨hr, (ite_eq_left hr).symm⟩⟩
end

end Facts.Answers
