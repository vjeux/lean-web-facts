import Facts.JsonParse
import Facts.Stretch
import Facts.Pages.AnswerHost

/-!
# No answer breaks a page

A `Plan` says how a page with unknown answers goes on: where an answer comes, where `JSON.parse` reads one, which questions are asked of it there, and which terms and
questions about Numbers and Strings there are. `check` runs the page once for each case, with unknowns. Whoever makes the plan is not trusted (`check_sound`, spec 027
FR6).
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

/-! ## Plans -/

inductive Plan where
  /-- The page comes to its end. -/
  | ends
  /-- The page asks for an answer, and gets one. -/
  | answer (next : Plan)
  /-- `JSON.parse` reads a text that nobody knows: there is one plan for the SyntaxError, and one for each form that is left after these questions. -/
  | parse (asked : List Json.Asked) (error : Plan) (each : List Plan)
  /-- There is a term for the value of an operation. -/
  | term (t : Term sorts) (rest : Plan)
  /-- It depends on the answer to a question about Numbers or Strings how it goes on. -/
  | ask (op : Op) (args : List (Val sorts)) (yes no : Plan)
deriving Inhabited

/-- A run with unknowns, without its host's operations. -/
structure Small where
  frames : List (Frame sorts)
  context : List Ref
  agent : Ref
  store : EcmaEngine.Store
  log : List (Noted sorts)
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
    K.withinJobs a.store.size a.jobs

/-- What is right between two nodes of a plan: the page is the run with unknowns, with these values in their place. The numbers from `k` on are free. -/
structure At (K : Knowledge sorts) (k : Nat) (a : Small) (F : Filling sorts) (d : Config (Page.M p) (hostOps (Page.M p))) : Prop where
  knows : Filling.Knows (M := Page.M p) F K
  closed : Knowledge.Closed (M := Page.M p) K
  plain : Plain F a.store.size
  below : ∀ r : Nat, (K.shape r).isSome = true → r < k
  frames : d.frames = a.frames.map F.frame
  context : d.context = a.context.map F.addr
  agent : d.agent = F.addr a.agent
  store : Filled F a.store d.store
  host : ∃ es, Logged d.host.ledger d.steps es ∧ Are (M := Page.M p) a.log es
  jobs : Jobs.Are (M := Page.M p) F a.jobs d.host
  idle : Idle d.host

variable {K : Knowledge sorts} {k : Nat} {a : Small} {F G : Filling sorts} {d : Config (Page.M p) (hostOps (Page.M p))} {seen : EcmaEngine.Store}

theorem At.under (h : At (p := p) K k a F d) (text : Ref) : Under (M := Page.M p) F (Filled F) (HostUnder (M := Page.M p) F) (a.conf (p := p) K text) d :=
  ⟨h.frames, h.context, h.agent, h.store, ⟨h.host, h.jobs, h.idle⟩⟩

/-- Where a run with unknowns comes to. -/
theorem At.of_under {c : Config (Page.M p) (unknownHost (Page.M p) K)} (hK : Filling.Knows (M := Page.M p) G K) (closed : Knowledge.Closed (M := Page.M p) K)
    (plain : Plain G c.store.size) (below : ∀ r : Nat, (K.shape r).isSome = true → r < k) (hu : Under (M := Page.M p) G (Filled G) (HostUnder (M := Page.M p) G) c d) : At (p := p) K k (ofConf c) G d :=
  ⟨hK, closed, plain, below, hu.frames, hu.context, hu.agent, hu.store, hu.host.logged, hu.host.jobs, hu.host.idle⟩

/-- No address leads out of it. -/
structure Whole (K : Knowledge sorts) (a : Small) : Prop where
  store : withinStore K a.store.size a.store = true
  frames : a.frames.all (K.withinFrame a.store.size) = true
  context : a.context.all (fun r => Nat.blt r a.store.size) = true
  agent : a.agent < a.store.size
  jobs : K.withinJobs a.store.size a.jobs = true

theorem whole_spec {K' : Knowledge sorts} (hs : withinStore K seen.size seen = true) (hK : K.Less K') (h : a.whole K' seen = true) : Whole K' a ∧ seen.size ≤ a.store.size := by
  simp only [Small.whole, Bool.and_eq_true] at h
  exact ⟨⟨withinSince_sound hs hK h.1.1.1.1, h.1.1.1.2, h.1.1.2, Nat.blt_eq.mp h.1.2, h.2⟩, withinSince_size h.1.1.1.1⟩

/-- The same under another filling that says the same of it. -/
theorem At.agree (h : At (p := p) K k a F d) (hw : Whole K a) (hA : Agree K a.store.size F G) {K' : Knowledge sorts} {k' : Nat}
    (hK : Filling.Knows (M := Page.M p) G K') (closed : Knowledge.Closed (M := Page.M p) K') (plain : Plain G a.store.size)
    (below : ∀ r : Nat, (K'.shape r).isSome = true → r < k') (filled : Filled G a.store d.store) : At (p := p) K' k' a G d := by
  exact ⟨hK, closed, plain, below, h.frames.trans (hA.frames hw.frames), h.context.trans (context_agree hA hw.context), h.agent.trans (hA.addr _ hw.agent), filled, h.host, h.jobs.agree hA hw.jobs, h.idle⟩

/-! ## What is known grows -/

theorem withinStore_less {K K' : Knowledge sorts} {σ : EcmaEngine.Store} (hK : K.Less K') (h : withinStore K σ.size σ = true) : withinStore K' σ.size σ = true := by
  refine List.all_eq_true.2 fun r hr => ?_
  have := List.all_eq_true.1 h r hr
  revert this
  cases σ.cell? r with
  | none => exact id
  | some c => exact withinCell_mono hK (Nat.le_refl _)

theorem Whole.less {K K' : Knowledge sorts} (hK : K.Less K') (h : Whole K a) : Whole K' a :=
  ⟨withinStore_less hK h.store, List.all_eq_true.2 fun f hf => Knowledge.withinFrame_mono hK (Nat.le_refl _) (List.all_eq_true.1 h.frames f hf), h.context, h.agent, Knowledge.withinJobs_mono hK (Nat.le_refl _) h.jobs⟩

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
theorem At.also (h : At (p := p) K k a F d) (hw : Whole K a) {t : Term sorts} (ht : Term.fits (M := Page.M p) K t = true) (hk : t.ref = k)
    (size : a.store.size ≤ k) : At (p := p) (Knowledge.also (M := Page.M p) K t) (k + 1) a (Filling.also (M := Page.M p) F t) d := by
  have next := h.knows.also h.closed ht
  have hA : Agree K a.store.size F (Filling.also (M := Page.M p) F t) := also_agree (M := Page.M p) (Bool.and_eq_true_iff.1 ht).1 (by rw [hk]; exact h.below) (by rw [hk]; exact size)
  refine h.agree hw hA next.1 next.2 ⟨rfl, h.plain.shared, h.plain.stays, h.plain.secret, h.plain.unsaid⟩ (fun r hr => ?_) ?_
  · have hr : (if (r : Nat) = t.ref ∧ t.shape.isMarked = false then some t.shape else K.shape r).isSome = true := hr
    split at hr
    · next c => have e : (r : Nat) = k := c.1.trans hk; omega
    · have := h.below r hr; omega
  · exact h.store.agree hA rfl (fun r hr => hr) (fun _ => by show F.fixed _ = false; exact h.plain.fixed _) hw.store

/-- With the answer to a question. -/
theorem At.assume (h : At (p := p) K k a F d) {op : Op} {args : List (Val sorts)} {ss : List Shape} (hs : Knowledge.shapesOf (M := Page.M p) K args = some ss) (hq : op.asks ss = true) :
    ∃ b, At (Knowledge.assume (M := Page.M p) K op args b) k a F d := by
  obtain ⟨b, hb⟩ := Op.asks_sound (shapesOf_have h.knows hs) hq
  obtain ⟨h₁, h₂⟩ := h.knows.assume h.plain.both h.closed (by rw [hs]; rfl) hb
  exact ⟨b, h₁, h₂, h.plain, h.below, h.frames, h.context, h.agent, h.store, h.host, h.jobs, h.idle⟩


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
          | true => some ⟨f, pc, L, dst, fs, d, r, ⟨o, q, m⟩, e⟩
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

/-- spec 027 FR5: the real run gets past the call, and is then where the run with unknowns is after the error, or after one of the forms. -/
theorem At.parse {P : Machine.Program} (h : At (p := p) K k a F d) (hw : Whole K a) (size : a.store.size ≤ k) (hm : K.marks a.store.size = .anything)
    (json : ParsesJson (p := p) (answers := Intl.Zones.answers p) P (hostOps (Page.M p))) {c : Call} (hc : callOf p P K a = some c) (fs : List Answer)
    (covers : ∀ v : Json.Value, ∃ f ∈ fs, f.isPlain = true ∧ Has f v) :
    ∃ d' G, Comes P (hostOps (Page.M p)) d d' ∧
      (At (p := p) (K.more a.store.size k (errorCells c.error a.store.size) []) k (c.after a (.throw (.obj a.store.size)) (errorCells c.error a.store.size)) G d' ∨
        ∃ f ∈ fs, let s := Json.small c.protos (a.store.size + 1) k f
          At (p := p) (K.more a.store.size k (valueCells c.protos a.store.size k f) s.shapes) (k + s.shapes.length)
            (c.after a (.normal (.record a.store.size)) (valueCells c.protos a.store.size k f)) G d') := by
  obtain ⟨hf, ⟨path, x, hl, hx⟩, hshape, room, ho, hq, he, lo, lq, le⟩ := callOf_spec hc
  -- the text that the real run has there
  obtain ⟨⟨w, _⟩, hu, hh⟩ := h.knows.has c.text _ hshape
  obtain ⟨t, rfl, ht⟩ : ∃ t, w = .str t ∧ t.length ≤ c.protos.most := by
    revert hh; intro hh; cases hh with | string t ht => exact ⟨t, rfl, ht⟩
  have value : F.val (.sym c.text) = .str t := F.val_sym_unknown hu
  obtain ⟨ds, dx, dg, dτ, dh, dk⟩ := d
  obtain ⟨hK, closed, plain, below, hframes, hctx, hag, hfill, hhost, hjobs, hidle⟩ := id h
  simp only at hframes hctx hag hfill hhost hjobs hidle
  rw [hf] at hframes
  simp only [List.map_cons, Filling.frame] at hframes
  subst hframes
  obtain ⟨q', hdef, hshort, hbind, hends⟩ := json dx dg dτ t _ _ _ (Nat.le_trans (Nat.add_le_add_right ht 3) room) (protoOf_filled h ho fun _ => F.hidden_plain rfl _) (protoOf_filled h hq fun _ => F.hidden_plain rfl _)
    (protoOf_filled h he fun _ => F.hidden_plain rfl _)
  have arg : Machine.evalArgs (M := Page.M p) ⟨P, c.below.map F.frame, dx, dg⟩ (F.locals c.locals) [.var x] dτ = .ok [.str t] dτ := by
    show prependTo (local? (F.locals c.locals) x) (.ok [] dτ) = _
    have e : local? (F.locals c.locals) x = Val.str t := (F.local?_locals c.locals x).trans ((congrArg F.val hx).trans value)
    exact congrArg (fun v : Val sorts => prependTo (M := Page.M p) v (.ok [] dτ)) e
  have first := goes_to (M := Page.M p) (H := hostOps (Page.M p)) (P := P) (cx := dx) (ag := dg) (σ := dτ) (σ' := dτ) (σ'' := dτ) (dst := c.dst) hl arg rfl rfl hdef hbind (by unfold Proc.known; rw [hshort])
  obtain ⟨j, w, τ', rest, hgrow, gives⟩ := hends c.result c.alg (c.pc + 1) (F.locals c.locals) c.dst (c.below.map F.frame) trivial
  have comes := (comes_of_goes (first.trans rest) dh dk).comes
  have ready : Ready (p := p) (answers := Intl.Zones.answers p) F K a.store dτ c.protos c.error k := ⟨hK, closed, plain, hfill, hw.store, fun r hr => hr.elim (below r) fun h => Nat.lt_of_lt_of_le h size, hm, lo, lq, le⟩
  have logged : ∃ es, Logged dh.ledger (dk + (1 + j)) es ∧ Are (M := Page.M p) a.log es := hhost.imp fun _ h => ⟨h.1.later (Nat.le_add_right _ _), h.2⟩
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
  cases gives with
  | @value v w' rs r node is record apart new =>
    obtain ⟨f, hfm, hp, hhas⟩ := covers v
    obtain ⟨G, after, at_, nb⟩ := value_after ready hgrow (is.more ht) record apart new hp hhas
    refine ⟨_, G, comes, .inr ⟨f, hfm, after.knows, after.closed, ?_, fun r hr => more_below below r hr, ?_, ?_, ?_, after.filled, logged, hjobs.agree after.agree hw.jobs, hidle⟩⟩
    · show Plain G (grown a.store _).size
      rw [grown_size, List.length_map]; exact after.plain
    · exact frames after.agree (by show Val.normal (.record (G.addr a.store.size)) = _; rw [at_])
    · exact hctx.trans (context_agree after.agree hw.context)
    · exact hag.trans (after.agree.addr _ hw.agent)
  | @error e l is ne new =>
    obtain ⟨G, after, at_, nb⟩ := error_after ready hgrow is ne new
    refine ⟨_, G, comes, .inl ⟨after.knows, after.closed, ?_, fun r hr => more_below (shapes := []) below r hr, ?_, ?_, ?_, after.filled, logged, hjobs.agree after.agree hw.jobs, hidle⟩⟩
    · show Plain G (grown a.store _).size
      rw [grown_size, List.length_map]; exact after.plain
    · exact frames after.agree (by show Val.throw (.obj (G.addr a.store.size)) = _; rw [at_])
    · exact hctx.trans (context_agree after.agree hw.context)
    · exact hag.trans (after.agree.addr _ hw.agent)


/-! ## The check -/

/-- Where the run with unknowns comes to: its end, an answer, or a call of ParseJSON. After a call that has a summary what has changed is looked at. -/
def runs (P : Machine.Program) (budget : Nat) (K : Knowledge sorts) (text : Ref) (a : Small) : Option (Halt (Config (Page.M p) (unknownHost (Page.M p) K))) :=
  Knowledge.stretch (M := Page.M p) K Summary.all P (callsParse P)
    (fun seen c => match withinFrom (answers := Intl.Zones.answers p) K (Knowledge.insideAnswers (M := Page.M p) K) seen c with | true => some c.store | false => none) budget a.store (a.conf K text)

def Noted.isError : Noted sorts → Bool
  | .error _ _ => true
  | .line _ => false

/-- Whether nothing in the log is an error that nobody caught. -/
def Small.isQuiet (a : Small) : Bool := !a.log.any Noted.isError

/-- What is known when the next answer comes: its text is an unknown String. -/
def withText (p : EcmaEngine.Profile) (K : Knowledge sorts) (n k : Nat) : Knowledge sorts := K.more n k [] [.string (mostUnits (Page.M p))]

mutual
/-- Whether the plan is one for the page from here on, and no case of it comes to an error that nobody catches. The numbers from `k` on are free for unknowns, and no cell
may get one. -/
def check (P : Machine.Program) (budget : Nat) : Plan → Knowledge sorts → Nat → Small → Bool
  | .ends, K, k, a => match runs (p := p) P budget K k a with
    | some (.ends c) => (ofConf c).isQuiet
    | _ => false
  | .answer next, K, k, a => match runs (p := p) P budget K k a with
    | some (.waits c) =>
      let b := ofConf c
      let K' := withText p K b.store.size k
      b.whole K a.store && b.isQuiet && Nat.ble b.store.size k && match Knowledge.step (M := Page.M p) K' P (unknownHost (Page.M p) K') (b.conf K' k) with
        | .needs _ g => match g true with
          | some c => (ofConf c).whole K' b.store && (g false).isNone && check P budget next K' (k + 1) (ofConf c)
          | none => false
        | _ => false
    | _ => false
  | .term t rest, K, k, a => t.fits (M := Page.M p) K && Nat.beq t.ref k && Nat.ble a.store.size k && check P budget rest (Knowledge.also (M := Page.M p) K t) (k + 1) a
  | .ask op args yes no, K, k, a => (match Knowledge.shapesOf (M := Page.M p) K args with | some ss => op.asks ss | none => false) &&
      check P budget yes (Knowledge.assume (M := Page.M p) K op args true) k a && check P budget no (Knowledge.assume (M := Page.M p) K op args false) k a
  | .parse asked error each, K, k, a => match runs (p := p) P budget K k a with
    | some (.sees c) =>
      let b := ofConf c
      let n := b.store.size
      match callOf p P K b with
      | some c =>
        let K₁ := K.more n k (errorCells c.error n) []
        let a₁ := c.after b (.throw (.obj n)) (errorCells c.error n)
        b.whole K a.store && Nat.ble n k && decide (K.marks n = .anything) && a₁.whole K₁ b.store && check P budget error K₁ k a₁ && checkEach P budget each K k c b (forms asked)
      | none => false
    | _ => false
/-- The same for each form of an answer. -/
def checkEach (P : Machine.Program) (budget : Nat) : List Plan → Knowledge sorts → Nat → Call → Small → List Answer → Bool
  | [], _, _, _, _, fs => fs.isEmpty
  | plan :: plans, K, k, c, b, f :: fs =>
    let n := b.store.size
    let s := Json.small c.protos (n + 1) k f
    let K₁ := K.more n k (valueCells c.protos n k f) s.shapes
    let a₁ := c.after b (.normal (.record n)) (valueCells c.protos n k f)
    f.isPlain && a₁.whole K₁ b.store && check P budget plan K₁ (k + s.shapes.length) a₁ && checkEach P budget plans K k c b fs
  | _ :: _, _, _, _, _, [] => false
end

/-! ## What the check says -/

/-- The real host logs no error, if none is noted here. -/
theorem quiet_log : ∀ {log : List (Noted sorts)} {es : List Entry}, Are (M := Page.M p) log es → log.any Noted.isError = false → ∀ e ∈ es, e.error? = none
  | _, _, .nil, _ => fun _ h => absurd h List.not_mem_nil
  | a :: as, _, .cons (e := e) ha hs, hq => by
    rw [List.any_cons, Bool.or_eq_false_iff] at hq
    intro e' he
    rcases List.mem_cons.1 he with rfl | he
    · cases a with
      | error => cases hq.1
      | line text =>
        cases text with
        | some s => rw [show e' = .effect _ from ha]; rfl
        | none => cases e' <;> first | rfl | cases (show Entry.isEffect _ = true from ha)
    · exact quiet_log hs hq.2 e' he

/-- Whatever the choices are, a run from there ends, not because the model gives up, and no error is reported that nobody catches. -/
def Safe {M : Model} (S : ScriptRun M) (c : Config M S.H) : Prop := ∀ cs, ∃ how o, S.Ends c cs how o ∧ how.known = true ∧ ∀ e ∈ o.log, e.error? = none

theorem Safe.before {M : Model} {S : ScriptRun M} {c d : Config M S.H} (h : Comes S.P S.H c d) (hd : Safe S d) : Safe S c := fun cs =>
  let ⟨how, o, ⟨r, hr, e, eo⟩, known, quiet⟩ := hd cs
  ⟨how, o, ⟨r, h.runs hr, e, eo⟩, known, quiet⟩

variable {P : Machine.Program}

/-- What a place in the run with unknowns shows, when nothing in its log is an error. -/
theorem shows {log : List (Noted sorts)} (host : ∃ es, Logged d.host.ledger d.steps es ∧ Are (M := Page.M p) log es) (hq : log.any Noted.isError = false) :
    ∀ e ∈ (shown ((page p P).observe d)).log, e.error? = none := by
  obtain ⟨es, hl, are⟩ := host
  rw [show shown ((page p P).observe d) = view es "" from hl.shown ""]
  exact quiet_log are hq

/-- Where the run with unknowns comes to, as it is known between two nodes of a plan. -/
theorem runs_sound (right : ∀ s ∈ (Summary.all : List (Summary (Page.M p))), s.Right P) (h : At (p := p) K k a F d) (hw : Whole K a) {budget : Nat}
    {x : Halt (Config (Page.M p) (unknownHost (Page.M p) K))} (hr : runs (p := p) P budget K k a = some x) :
    Halts (answers := Intl.Zones.answers p) (H := unknownHost (Page.M p) K) (H' := hostOps (Page.M p)) P (HostUnder (M := Page.M p)) K (callsParse P) F d x :=
  stretch_sound (answers := Intl.Zones.answers p) (H := unknownHost (Page.M p) K) (H' := hostOps (Page.M p)) (HR := HostUnder (M := Page.M p))
    (host := Knowledge.insideAnswers (M := Page.M p) K) (to := fun F s _ => standsFor (M := Page.M p) F.unknown s) right (fun F _ _ _ _ j h => HostUnder.lasts (M := Page.M p) F j h)
    (fun hA _ hi h => HostUnder.agree (M := Page.M p) h hA hi) h.closed (fun F hF nb => host_goes (M := Page.M p) nb (Exact.fills p _ F) hF) hr hw.store h.knows h.plain.both (h.under k)

/-- What the check says of each form. -/
theorem each_form {budget : Nat} {c : Call} {b : Small} : ∀ (plans : List Plan) {fs : List Answer}, checkEach (p := p) P budget plans K k c b fs = true → ∀ f ∈ fs,
    ∃ plan ∈ plans, (c.after b (.normal (.record b.store.size)) (valueCells c.protos b.store.size k f)).whole
      (K.more b.store.size k (valueCells c.protos b.store.size k f) (Json.small c.protos (b.store.size + 1) k f).shapes) b.store = true ∧
      check (p := p) P budget plan (K.more b.store.size k (valueCells c.protos b.store.size k f) (Json.small c.protos (b.store.size + 1) k f).shapes)
        (k + (Json.small c.protos (b.store.size + 1) k f).shapes.length) (c.after b (.normal (.record b.store.size)) (valueCells c.protos b.store.size k f)) = true
  | [], fs, h, f, hf => by
    unfold checkEach at h
    rw [List.isEmpty_iff.1 h] at hf; cases hf
  | plan :: plans, [], h, f, hf => by cases hf
  | plan :: plans, g :: fs, h, f, hf => by
    simp only [checkEach, Bool.and_eq_true] at h
    obtain ⟨⟨⟨_, h₁⟩, h₂⟩, h₃⟩ := h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨plan, List.mem_cons_self, h₁, h₂⟩
    · obtain ⟨q, hq, h⟩ := each_form plans h₃ f hf
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

theorem each_plain {budget : Nat} {c : Call} {b : Small} : ∀ (plans : List Plan) {fs : List Answer}, checkEach (p := p) P budget plans K k c b fs = true → ∀ f ∈ fs, f.isPlain = true
  | [], fs, h, f, hf => by
    unfold checkEach at h
    rw [List.isEmpty_iff.1 h] at hf; cases hf
  | plan :: plans, [], h, f, hf => by cases hf
  | plan :: plans, g :: fs, h, f, hf => by
    simp only [checkEach, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact h.1.1.1
    · exact each_plain plans h.2 f hf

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
theorem At.text (h : At (p := p) K k a F d) (hw : Whole K a) (size : a.store.size ≤ k) (t : Option (List Nat)) (ht : ∀ u, t = some u → (Page.M p).strLength ((Page.M p).strOfUnits u) ≤ mostUnits (Page.M p)) :
    ∃ G, At (p := p) (withText p K a.store.size k) (k + 1) a G d ∧ ∀ u, t = some u → G.unknown k = some ⟨.str ((Page.M p).strOfUnits u), rfl⟩ := by
  let w : Lang := ⟨.str ((Page.M p).strOfUnits (t.getD [])), rfl⟩
  have len : (Page.M p).strLength ((Page.M p).strOfUnits (t.getD [])) ≤ mostUnits (Page.M p) := by
    cases t with
    | none => rw [(Page.M p).laws.strLength_eq, (Page.M p).laws.strUnits_of _ (by simp)]; exact Nat.zero_le _
    | some u => exact ht u rfl
  have fresh : Fresh F a.store.size d.store.size d.store.size [] :=
    { grows := Nat.le_refl _, old := fun r hr => h.store.addr_lt hr, new := fun _ h => absurd h List.not_mem_nil, apart := .nil, alone := h.plain.shared }
  have agree : Agree K a.store.size F (F.more fresh k [w] [] none) :=
    more_agree fresh h.plain (fun r hr => hr.elim (h.below r) fun hr => Nat.lt_of_lt_of_le hr size) (fun _ _ e => by cases e) h.knows.unknown_ne
  have knows := more_knows (p := p) (answers := Intl.Zones.answers p) (m := none) (us := [w]) (shapes := [.string (mostUnits (Page.M p))]) (cells := []) fresh h.plain h.knows h.closed h.below
    (fun _ _ e => by cases e) rfl fun i s u hs hu => by
      cases i with
      | zero => cases hs; cases hu; exact .string _ len
      | succ i => cases hs
  have filled := more_filled (m := none) (us := [w]) (k := k) (cells := []) h.store (.refl _) hw.store fresh agree rfl fun _ _ h => by cases h
  refine ⟨F.more fresh k [w] [] none, h.agree hw agree knows.1 knows.2 (more_plain fresh h.plain) (fun r hr => more_below h.below r hr) filled, fun u hu => ?_⟩
  subst hu
  show (atFrom k [w] k).or _ = _
  rw [show atFrom k [w] k = some w from (atFrom_add k [w] 0).trans rfl]; rfl

/-- A page that waits for an answer: what it does with each choice, when the run with unknowns gets an answer whose text is unknown. -/
theorem At.waits {P : Machine.Program} (h : At (p := p) K k a F d) (hw : Whole K a) (size : a.store.size ≤ k) {x : Config (Page.M p) (unknownHost (Page.M p) (withText p K a.store.size k))}
    {g : Bool → Option (Config (Page.M p) (unknownHost (Page.M p) (withText p K a.store.size k)))}
    (hs : Knowledge.step (M := Page.M p) (withText p K a.store.size k) P (unknownHost (Page.M p) (withText p K a.store.size k)) (a.conf (withText p K a.store.size k) k) = .needs x g)
    (hno : g false = none) : ∃ f, step P (hostOps (Page.M p)) d = .needs d f ∧ ∀ ch, match textOf? (Page.M p) ch with
      | none => f ch = none
      | some _ => ∃ G, At (p := p) (withText p K a.store.size k) (k + 1) a G d ∧ ((g true = none ∧ f ch = none) ∨
          ∃ c d', g true = some c ∧ f ch = some d' ∧ Under (M := Page.M p) G (Filled G) (HostUnder (M := Page.M p) G) c d') := by
  have each (t : Option (List Nat)) (ht : ∀ u, t = some u → (Page.M p).strLength ((Page.M p).strOfUnits u) ≤ mostUnits (Page.M p)) :
      ∃ G, At (p := p) (withText p K a.store.size k) (k + 1) a G d ∧ (∀ u, t = some u → G.unknown k = some ⟨.str ((Page.M p).strOfUnits u), rfl⟩) ∧
        ∃ f, step P (hostOps (Page.M p)) d = .needs d f ∧ ∀ ch y, standsFor (M := Page.M p) G.unknown ({ log := a.log, jobs := a.jobs, text := k } : Kept sorts) ch y → (g y = none ∧ f ch = none) ∨
          ∃ c d', g y = some c ∧ f ch = some d' ∧ Under (M := Page.M p) G (Filled G) (HostUnder (M := Page.M p) G) c d' := by
    obtain ⟨G, hG, hu⟩ := h.text hw size t ht
    have goes : HostGoes (unknownHost (Page.M p) (withText p K a.store.size k)) (hostOps (Page.M p)) (fun s _ => standsFor (M := Page.M p) G.unknown s) G (Filled G) (HostUnder (M := Page.M p) G) :=
      host_goes (M := Page.M p) hG.plain.both (Exact.fills p _ G) hG.knows
    obtain ⟨f, hf, all⟩ := waits_under (answers := Intl.Zones.answers p) (H := unknownHost (Page.M p) (withText p K a.store.size k)) (H' := hostOps (Page.M p)) (F := G)
      (to := fun F s _ => standsFor (M := Page.M p) F.unknown s) (HR := HostUnder (M := Page.M p)) hG.knows hG.plain.both goes (fun j h => HostUnder.lasts (M := Page.M p) G j h) hs (hG.under k)
    exact ⟨G, hG, hu, f, hf, all⟩
  obtain ⟨_, _, _, f, hf, _⟩ := each none fun _ h => by cases h
  refine ⟨f, hf, fun ch => ?_⟩
  cases ht : textOf? (Page.M p) ch with
  | none =>
    obtain ⟨_, _, _, f', hf', all⟩ := each none fun _ h => by cases h
    obtain rfl : f' = f := by rw [hf] at hf'; injection hf' with _ e; exact e.symm
    rcases all ch false (by unfold standsFor; rw [ht]) with ⟨_, e⟩ | ⟨_, _, e, _⟩
    · exact e
    · rw [hno] at e; cases e
  | some t =>
    obtain ⟨G, hG, hu, f', hf', all⟩ := each (some t) fun u h => by cases h; exact textOf_length ht
    obtain rfl : f' = f := by rw [hf] at hf'; injection hf' with _ e; exact e.symm
    exact ⟨G, hG, all ch true (by unfold standsFor; rw [ht]; exact ⟨rfl, hu t rfl⟩)⟩

/-- spec 027 FR6: where the check says yes to a plan, no list of choices leads to an error that nobody catches, and no run ends because the model gives up. What
`JSON.parse` does is taken for granted (`ParsesJson`). -/
theorem check_sound (right : ∀ s ∈ (Summary.all : List (Summary (Page.M p))), s.Right P) (json : ParsesJson (p := p) (answers := Intl.Zones.answers p) P (hostOps (Page.M p))) {budget : Nat} :
    ∀ (plan : Plan) {K : Knowledge sorts} {k : Nat} {a : Small} {F : Filling sorts} {d : Config (Page.M p) (hostOps (Page.M p))}, check (p := p) P budget plan K k a = true →
      At (p := p) K k a F d → Whole K a → Safe (page p P) d
  | .ends, K, k, a, F, d, hc, h, hw => by
    unfold check at hc
    split at hc
    case h_2 => cases hc
    next c hr =>
    cases runs_sound right h hw hr with
    | ends hd hs hG hK hu =>
    refine .before hd fun cs => ⟨.done, _, ⟨_, .done hs, rfl, rfl⟩, rfl, ?_⟩
    exact shows hu.host.logged (by simpa [Small.isQuiet, ofConf] using hc)
  | .term t rest, K, k, a, F, d, hc, h, hw => by
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨ht, hk⟩, size⟩, hc⟩ := hc
    exact check_sound right json rest hc (h.also hw ht (Nat.beq_eq.mp hk) (Nat.ble_eq.mp size)) (hw.less (also_less K t))
  | .ask op args yes no, K, k, a, F, d, hc, h, hw => by
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨⟨hq, hy⟩, hn⟩ := hc
    split at hq
    case h_2 => cases hq
    next ss hs =>
    obtain ⟨b, h⟩ := h.assume hs hq
    cases b with
    | true => exact check_sound right json yes hy h (hw.less (assume_less K op args true))
    | false => exact check_sound right json no hn h (hw.less (assume_less K op args false))
  | .answer next, K, k, a, F, d, hc, h, hw => by
    unfold check at hc
    split at hc
    case h_2 => cases hc
    next c hr =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hwb, hq⟩, size⟩, hc⟩ := hc
    obtain ⟨hw', grown⟩ := whole_spec hw.store (.refl K) hwb
    cases runs_sound right h hw hr with
    | waits hd hG hK hu hn =>
    have hb : At (p := p) K k (ofConf c) _ _ := .of_under hK h.closed (h.plain.moved hG grown) h.below hu
    refine .before hd fun cs => ?_
    split at hc
    case h_2 => cases hc
    next x g hs =>
    split at hc
    case h_2 => cases hc
    next c₁ hc₁ =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hc, hno⟩, hnext⟩ := hc
    obtain ⟨hw₁, grown₁⟩ := whole_spec hw'.store (more_less K _ _ _ _) hc
    obtain ⟨f', hf', each⟩ := hb.waits hw' (Nat.ble_eq.mp size) hs (Option.isNone_iff_eq_none.1 hno)
    have quiet := shows (P := P) hb.host (by simpa [Small.isQuiet] using hq)
    cases cs with
    | nil => exact ⟨.needsChoice, _, ⟨_, .needsChoice hf', rfl, rfl⟩, rfl, quiet⟩
    | cons ch cs =>
      have each := each ch
      split at each
      · exact ⟨.stop .invalidChoice, _, ⟨_, .invalidChoice hf' each, rfl, rfl⟩, rfl, quiet⟩
      · obtain ⟨G, hG, ⟨e, _⟩ | ⟨c₂, d₂, e, e', hu₂⟩⟩ := each
        · rw [hc₁] at e; cases e
        · rw [hc₁] at e; cases e
          obtain ⟨how, o, ⟨r, hr, e, eo⟩, known, quiet⟩ :=
            check_sound right json next hnext (.of_under hG.knows hG.closed (hG.plain.moved (.refl G) grown₁) hG.below hu₂) hw₁ cs
          exact ⟨how, o, ⟨r, .choice (Step_of_needs hf' e') hr, e, eo⟩, known, quiet⟩
  | .parse asked error each, K, k, a, F, d, hc, h, hw => by
    unfold check at hc
    split at hc
    case h_2 => cases hc
    next c hr =>
    dsimp only at hc
    split at hc
    case h_2 => cases hc
    next c' hcall =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hwb, size⟩, hm⟩, hw₁⟩, hc₁⟩, hc₂⟩ := hc
    obtain ⟨hw', grown⟩ := whole_spec hw.store (.refl K) hwb
    cases runs_sound right h hw hr with
    | sees hd hG hK hu is =>
    have hb : At (p := p) K k (ofConf c) _ _ := .of_under hK h.closed (h.plain.moved hG grown) h.below hu
    refine .before hd ?_
    obtain ⟨d', G, comes, here⟩ := hb.parse hw' (Nat.ble_eq.mp size) hm json hcall (forms asked) fun v => by
      obtain ⟨f, hf, hv⟩ := covers asked v
      exact ⟨f, hf, each_plain each hc₂ f hf, hv⟩
    refine .before comes ?_
    rcases here with here | ⟨f, hf, here⟩
    · exact check_sound right json error hc₁ here (whole_spec hw'.store (more_less K _ _ _ _) hw₁).1
    · obtain ⟨plan, hm, hw₂, hc₃⟩ := each_form each hc₂ f hf
      exact check_sound right json plan hc₃ here (whole_spec hw'.store (more_less K _ _ _ _) hw₂).1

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

/-- The page where it is, as a run with unknowns, when it has logged no error and nothing but promise jobs waits. -/
def smallOf (d : Config (Page.M p) (hostOps (Page.M p))) : Option Small :=
  match logged? d.host.ledger d.steps with
  | some es => match es.all Entry.isEffect && Facts.idle d.host with
    | true => some ⟨d.frames, d.context, d.agent, d.store, es.map fun _ => .line none, Jobs.of d.host⟩
    | false => none
  | none => none

/-- The numbers of the unknowns begin here: no store has as many cells. -/
def firstUnknown : Nat := 2 ^ 42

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
  obtain ⟨he, hq⟩ := Bool.and_eq_true_iff.1 hq
  have are : ∀ {es : List Entry}, es.all Entry.isEffect = true → Are (M := Page.M p) (es.map fun _ => .line none) es := by
    intro es
    induction es with
    | nil => exact fun _ => .nil
    | cons e es ih => exact fun h => let ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h; .cons h₁ (ih h₂)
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
  have frames : d.frames = List.map asItIs.frame d.frames := ((List.map_congr_left fun f _ => frame f).trans (List.map_id' _)).symm
  have context : d.context = List.map asItIs.addr d.context := (List.map_id' _).symm
  exact ⟨⟨knows, closed, ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩, below, frames, context, rfl, Filled.allBut _ _, ⟨es, logged?_spec hl, are he⟩, Jobs.of_are (M := Page.M p) asItIs_val _, idle_spec hq⟩, rfl⟩

/-- Whether the plan is one for a page from its first answer on, in one engine. -/
def checkPage (P : Machine.Program) (budget : Nat) (src : Source) (plan : Plan) : Bool :=
  match comesTo P budget ((page p P).start src) with
  | some d => match smallOf d with
    | some a => withinStore nothingYet a.store.size a.store && a.frames.all (nothingYet.withinFrame a.store.size) && a.context.all (fun r => Nat.blt r a.store.size) && Nat.blt a.agent a.store.size &&
        nothingYet.withinJobs a.store.size a.jobs && check (p := p) P budget plan nothingYet firstUnknown a
    | none => false
  | none => false

/-- spec 027 FR6: no list of answers leads a page to an error that nobody catches, when the check says yes to a plan for it. -/
theorem checkPage_sound (right : ∀ s ∈ (Summary.all : List (Summary (Page.M p))), s.Right P) (json : ParsesJson (p := p) (answers := Intl.Zones.answers p) P (hostOps (Page.M p))) {budget : Nat} {src : Source}
    {plan : Plan} (h : checkPage (p := p) P budget src plan = true) : Safe (page p P) ((page p P).start src) := by
  unfold checkPage at h
  split at h
  case h_2 => cases h
  next d hd =>
  split at h
  case h_2 => cases h
  next a ha =>
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, hc⟩ := h
  exact .before (comesTo_sound hd) (check_sound right json plan hc (smallOf_at ha).1 ⟨h₁, h₂, h₃, Nat.blt_eq.mp h₄, h₅⟩)


/-! ## In every browser -/

/-- In the engine of each browser, whatever texts the answers are: no error is reported that nobody catches, and no run ends because the model gives up. -/
def NoAnswerBreaks (src : Source) : Prop := ∀ p ∈ Page.browsers, Safe (page p) ((page p).start src)

/-- What is taken for granted of `JSON.parse` on this page, in each engine. -/
def JsonIsParsed : Prop := ∀ p ∈ Page.browsers, ParsesJson (p := p) (answers := Intl.Zones.answers p) (program p).plain (hostOps (Page.M p))

/-- spec 027 FR6: no answer breaks a page that has a plan which the check says yes to, in each engine. -/
theorem never_throws (json : JsonIsParsed) {budget : Nat} {src : Source} {plan : EcmaEngine.Profile → Plan}
    (h : ∀ p ∈ Page.browsers, checkPage (p := p) (program p).plain budget src (plan p) = true) : NoAnswerBreaks src := fun p hp =>
  checkPage_sound (Summary.all_right (has_steps p) (Click.has_room p hp) (Click.has_bits p hp)) (json p hp) (h p hp)


end

end Facts.Answers
