import Facts.Matching
import Facts.Pages.AnswerState

/-!
# Where `exec` looks through a text that nobody knows

A run with unknowns that comes to step 13 of RegExpBuiltinExec with an unknown text, and a pattern that is one set of characters, can go on behind the loop: with *null*
when no code unit of the text is in the set, and else with a new MatchState behind the first one that is (`Facts.Matching.looks_for`). Which of the two it is, is whether
the value of an operation, `Op.first`, is less than the length of the text. So two scripts that look for the same set in the same text find the same place (spec 028 FR3,
spec 027 FR8).
-/

namespace Facts.Answers

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json Facts.Matching

section
variable {p : EcmaEngine.Profile}

/-- RegExpBuiltinExec at step 13, where it makes the List of an unknown text's characters, with a pattern that is one set of characters. -/
structure Look where
  locals : Array (Val sorts)
  dst : Nat
  below : List (Frame sorts)
  /-- the Symbol of the text -/
  text : Ref
  /-- the pattern's RegExp Record, and its set -/
  rer : Ref
  set : CharSet
  /-- the place of the first code unit that is in the set, and the one behind it -/
  place : Val sorts
  next : Val sorts
  /-- whether there is one -/
  found : Bool

/-- Whether an algorithm called the innermost one. -/
def isCalled : List (Frame sorts) → Bool
  | .alg _ _ _ _ :: _ => true
  | _ => false

/-- Whether two values are the same. -/
def isIt (v w : Val sorts) : Bool := decide (v = w)

/-- Whether the locals of RegExpBuiltinExec are those of a pattern without flags that matter, and its Record is one. -/
def isSimple (p : EcmaEngine.Profile) (σ : EcmaEngine.Store) (L : Array (Val sorts)) (rer : Ref) : Bool :=
  Nat.ble 64 (Page.M p).limits.bigIntBits && Nat.beq L.size 36 && decide (local? L 3 = .math (.int 0)) && decide (local? L 5 = .bool false) && decide (local? L 6 = .bool false) &&
    decide (local? L 9 = .bool false) && decide (local? L 10 = .bool false) && decide (σ.field rer n%"IgnoreCase" = .bool false) && decide (σ.field rer n%"Unicode" = .bool false) &&
    decide (σ.field rer n%"UnicodeSets" = .bool false) && decide (σ.field rer n%"CapturingGroupsCount" = .math (.int 0))

/-- What the run looks for, when it is there, or which term or question is lacking. -/
def lookOf (p : EcmaEngine.Profile) (K : Knowledge sorts) (a : Small) : Told sorts Look :=
  match a.frames with
  | .alg f pc L dst :: fs => match Nat.beq f n%"RegExpBuiltinExec" && Nat.beq pc 30 && isCalled fs, local? L 1, local? L 8 with
    | true, .sym r, .closure b [.record rer, .closure c [.closure e [], .closure g [.record rer', .charSet A, .bool false, .enum forward]]] =>
      match K.shape r, Nat.beq b n%"CompilePattern@Pattern.1#01" && Nat.beq c n%"MatchSequence#01" && Nat.beq e n%"EmptyMatcher#01" && Nat.beq g n%"CharacterSetMatcher#01" &&
          Nat.beq rer' rer && Nat.beq forward n%"forward" && isSimple p a.store L rer with
      | some (.string most), true =>
        match Knowledge.lengthOf (M := Page.M p) K (.sym r), K.valueOf (.first A.chars) [.sym r] with
        | .ok n, .ok i => match K.valueOf .sum [i, .math (.int 1)], Knowledge.isAhead (M := Page.M p) K i n, isIt (local? L 2) n && Nat.ble most 9007199254740991 with
          | .ok next, .ok found, true => match K.within 0 i && K.within 0 next with
            | true => .ok ⟨L, dst, fs, r, rer, A, i, next, found⟩
            | false => .error none
          | .error q, _, _ | _, .error q, _ => .error q
          | _, _, false => .error none
        | .error q, _ | _, .error q => .error q
      | _, _ => .error none
    | _, _, _ => .error none
  | _ => .error none

/-- The cells of the new MatchState. Its input stays open: that is the List of the characters of a text that nobody knows. -/
def Look.cells (x : Look) (n : Nat) : List Open :=
  [{ cell := { kind := n%"MatchState", fields := [(n%"Input", mark n), (n%"EndIndex", x.next), (n%"Captures", .list (n + 1))] } }, listCell]

/-- Whether the run is at that step, with a text that nobody knows. There the steps of the standard can't go on. -/
def startsToLook {K : Knowledge sorts} (c : Config (Page.M p) (unknownHost (Page.M p) K)) : Bool :=
  match c.frames with
  | .alg f pc L _ :: _ => match Nat.beq f n%"RegExpBuiltinExec" && Nat.beq pc 30, local? L 1 with
    | true, .sym _ => true
    | _, _ => false
  | _ => false

/-- What is known behind the loop. -/
def Look.knows (x : Look) (K : Knowledge sorts) (k : Nat) (a : Small) : Knowledge sorts := match x.found with
  | true => K.more a.store.size k (x.cells a.store.size) []
  | false => K

theorem Look.knows_less (x : Look) (K : Knowledge sorts) (k : Nat) (a : Small) : K.Less (x.knows K k a) := by
  unfold Look.knows
  cases x.found with
  | true => exact more_less K _ _ _ _
  | false => exact .refl K

/-- The run behind the loop: at step 15, or back where `exec` was called. -/
def Look.after (x : Look) (a : Small) : Small := match x.found with
  | true => { a with
    frames := .alg n%"RegExpBuiltinExec" 95 (behind (setLocal x.locals 11 (mark a.store.size)) x.place a.store.size) x.dst :: x.below
    store := grown a.store ((x.cells a.store.size).map (·.cell)) }
  | false => match x.below with
    | .alg f pc L dst :: fs => { a with frames := .alg f pc (setLocal L x.dst (.normal .null)) dst :: fs }
    | _ => a

/-- What `lookOf` has looked at. -/
structure Look.Is (x : Look) (p : EcmaEngine.Profile) (K : Knowledge sorts) (a : Small) : Prop where
  frames : a.frames = .alg n%"RegExpBuiltinExec" 30 x.locals x.dst :: x.below
  below : ∃ f pc L dst fs, x.below = .alg f pc L dst :: fs
  size : x.locals.size = 36
  text : local? x.locals 1 = .sym x.text
  place : local? x.locals 3 = Prim.nat (M := Page.M p) 0
  isGlobal : local? x.locals 5 = .bool false
  isSticky : local? x.locals 6 = .bool false
  matcher : local? x.locals 8 = .closure n%"CompilePattern@Pattern.1#01" (patternCloser (M := Page.M p) x.rer x.set)
  isFull : local? x.locals 9 = .bool false
  going : local? x.locals 10 = .bool false
  shape : ∃ most, K.shape x.text = some (.string most) ∧ most ≤ 9007199254740991
  length : Knowledge.lengthOf (M := Page.M p) K (.sym x.text) = .ok (local? x.locals 2)
  first : K.valueOf (.first x.set.chars) [.sym x.text] = .ok x.place
  next : K.valueOf .sum [x.place, .math (.int 1)] = .ok x.next
  found : Knowledge.isAhead (M := Page.M p) K x.place (local? x.locals 2) = .ok x.found
  /-- No cell is in them, so they are the same wherever the cells are. -/
  lasting : K.within 0 x.place = true ∧ K.within 0 x.next = true
  bits : 64 ≤ (Page.M p).limits.bigIntBits
  record : IsPlainRecord (M := Page.M p) a.store x.rer

variable {K : Knowledge sorts} {k : Nat} {a : Small}

theorem lookOf_spec {x : Look} (h : lookOf p K a = .ok x) : x.Is p K a := by
  unfold lookOf at h
  split at h
  case h_2 => cases h
  next f pc L dst fs hf =>
  split at h
  case h_2 => cases h
  next r b rer c e g rer' A forward hat ht hm =>
  split at h
  case h_2 => cases h
  next most hs hb =>
  split at h
  case h_2 => cases h
  case h_3 => cases h
  next n i hn hi =>
  split at h
  case h_2 => cases h
  case h_3 => cases h
  case h_4 => cases h
  next next found hnext hfound hl =>
  split at h
  case h_2 => cases h
  next lasting =>
  cases h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, decide_eq_true_eq, isSimple, isIt] at hb hat hl
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bits, size⟩, h3⟩, h5⟩, h6⟩, h9⟩, h10⟩, r1⟩, r2⟩, r3⟩, r4⟩⟩ := hb
  obtain ⟨⟨rfl, rfl⟩, called⟩ := hat
  obtain ⟨rfl, few⟩ := hl
  refine ⟨hf, ?_, size, ht, h3, h5, h6, hm, h9, h10, ⟨most, hs, few⟩, hn, hi, hnext, hfound, Bool.and_eq_true_iff.1 lasting, bits, ⟨r1, r2, r3, r4⟩⟩
  cases fs with
  | nil => cases called
  | cons f fs => cases f with
    | alg f pc L dst => exact ⟨f, pc, L, dst, fs, rfl⟩
    | resumed => cases called

/-! ## What is new in the real store -/

/-- The cell at an address, by what the store says of it, when that is a kind and some fields, and nothing else. -/
theorem cell_of {τ : EcmaEngine.Store} {r : Ref} {kind : Name} {fields : List (Name × Val sorts)}
    (h : (Page.M p).contents τ r = { Contents.none sorts with kind := some kind, fields := fields }) : ∃ c, τ.cell? r = some c ∧ Only c kind fields [] := by
  have h : contentsOf (τ.cell? r) = { Contents.none sorts with kind := some kind, fields := fields } := (contents_eq p τ r).symm.trans h
  cases hc : τ.cell? r with
  | none => rw [hc] at h; cases congrArg Contents.kind h
  | some c =>
    rw [hc] at h
    have keys : c.props.toList.map Prod.fst = [] := congrArg Contents.propKeys h
    refine ⟨c, rfl, Option.some.inj (congrArg Contents.kind h), congrArg Contents.fields h, congrArg Contents.elems h, List.map_eq_nil_iff.1 keys, ?_, congrArg Contents.suspended h⟩
    cases hb : c.bindings.toList with
    | nil => rfl
    | cons b bs =>
      have no : c.bindings.get? b.1 = none := congrFun (congrArg Contents.binding h) b.1
      rw [Pairs.get?_eq, hb] at no
      unfold lookup at no
      rw [show Hashed.same b.1 b.1 = true from (Hashed.same_iff _ _).2 rfl] at no
      cases no

/-! ## The real run gets past the loop -/

variable {F G : Filling sorts} {d : Config (Page.M p) (hostOps (Page.M p))} {P : Machine.Program} {x : Look}

/-- What the values are that the run with unknowns has there. -/
structure Values (p : EcmaEngine.Profile) (F : Filling sorts) (x : Look) (t : Text) : Prop where
  text : F.val (.sym x.text) = .str t
  length : F.val (local? x.locals 2) = Prim.nat (M := Page.M p) ((Page.M p).strUnits t).length
  place : F.val x.place = Prim.nat (M := Page.M p) (firstOf x.set.chars ((Page.M p).strUnits t))
  next : F.val x.next = Prim.nat (M := Page.M p) (firstOf x.set.chars ((Page.M p).strUnits t) + 1)
  found : x.found = decide (firstOf x.set.chars ((Page.M p).strUnits t) < ((Page.M p).strUnits t).length)

theorem values_of (hF : Filling.Knows (M := Page.M p) F K) (is : x.Is p K a) {t : Text} (ht : F.val (.sym x.text) = .str t) : Values p F x t := by
  have place : F.val x.place = Prim.nat (M := Page.M p) (firstOf x.set.chars ((Page.M p).strUnits t)) :=
    hF.valueOf is.first (by show Op.value (M := Page.M p) _ [F.val (.sym x.text)] = _; rw [ht]; rfl)
  have length := lengthOf_sound (M := Page.M p) hF is.length ht
  refine ⟨ht, length, place, hF.valueOf is.next (by show Op.value (M := Page.M p) .sum [F.val x.place, .math (.int 1)] = _; rw [place]; rfl), ?_⟩
  rw [← isAhead_sound (M := Page.M p) hF place length is.found]
  exact decide_eq_decide.2 Int.ofNat_lt

/-- The locals of the real run there. -/
theorem begins_of (is : x.Is p K a) {t : Text} (v : Values p F x t) :
    Begins (M := Page.M p) (F.locals x.locals) t (F.addr x.rer) x.set := by
  have at_ (i : Nat) {v : Val sorts} (h : local? x.locals i = v) : local? (F.locals x.locals) i = F.val v := (F.local?_locals x.locals i).trans (congrArg F.val h)
  have sizes : (F.locals x.locals).size = x.locals.size := by show (x.locals.toList.map F.val).length = _; rw [List.length_map]; rfl
  exact ⟨sizes.trans is.size, (at_ 1 is.text).trans v.text, (F.local?_locals x.locals 2).trans v.length, at_ 3 is.place, at_ 5 is.isGlobal, at_ 6 is.isSticky, at_ 8 is.matcher, at_ 9 is.isFull,
    at_ 10 is.going⟩

/-- Its RegExp Record. -/
theorem record_of (is : x.Is p K a) {τ : EcmaEngine.Store} (h : Filled F a.store τ) : IsPlainRecord (M := Page.M p) τ (F.addr x.rer) := by
  have field (f : Name) {v : Val sorts} (hf : isSecret f = false) (hv : (Page.M p).field a.store x.rer f = v) : (Page.M p).field τ (F.addr x.rer) f = F.val v :=
    ((Exact.fills p (Intl.Zones.answers p) F).plain x.rer f h hf).trans (congrArg F.val hv)
  exact ⟨field _ rfl is.record.ignoreCase, field _ rfl is.record.unicode, field _ rfl is.record.unicodeSets, field _ rfl is.record.groups⟩

/-- spec 028 FR3: the real run gets past the loop, and is then where the run with unknowns is behind it. -/
theorem At.look (h : At (p := p) K k a F d) (hw : Whole p K a) (size : a.store.size ≤ k) (hm : K.marks a.store.size = .anything) (has : HasMatching P) (hx : lookOf p K a = .ok x) :
    ∃ d' G, Comes P (hostOps (Page.M p)) d d' ∧ At (p := p) (x.knows K k a) k (x.after a) G d' ∧ Later K (x.knows K k a) F G := by
  have is := lookOf_spec hx
  obtain ⟨most, hshape, few⟩ := is.shape
  obtain ⟨⟨w, _⟩, hu, hh⟩ := h.knows.has x.text _ hshape
  obtain ⟨t, rfl, ht⟩ : ∃ t, w = .str t ∧ t.length ≤ most := by
    revert hh; intro hh; cases hh with | string t ht => exact ⟨t, rfl, ht⟩
  have v := values_of h.knows is (F.val_sym_unknown hu)
  have short : ((Page.M p).strUnits t).length ≤ 9007199254740991 := by
    rw [← (Page.M p).laws.strLength_eq]; exact Nat.le_trans ht few
  obtain ⟨ds, dx, dg, dτ, dh, dk⟩ := d
  obtain ⟨hK, closed, plain, below, above, begins, marks, hframes, hctx, hag, hfill, hhost, hjobs, hidle⟩ := id h
  simp only at hframes hctx hag hfill hhost hjobs hidle
  rw [is.frames] at hframes
  simp only [List.map_cons, Filling.frame] at hframes
  subst hframes
  have looks := looks_for (M := Page.M p) (H := hostOps (Page.M p)) (cx := dx) (ag := dg) has (begins_of is v) (record_of is hfill) short is.bits
  have hframes := hw.frames
  rw [is.frames, List.all_cons, Bool.and_eq_true] at hframes
  obtain ⟨hfr, hbelow⟩ := hframes
  have logged {G : Filling sorts} (hA : Agree K a.store.size F G) (j : Nat) : Logged dh.ledger (dk + j) (a.log.map (Said.entry (M := Page.M p) G.unknown)) :=
    log_agree (p := p) hA hw.log ▸ hhost.later (Nat.le_add_right _ _)
  rcases looks with ⟨less, gets⟩ | ⟨all, ends⟩
  · -- there is one: the store gets a MatchState and its empty List
    have found : x.found = true := v.found.trans (decide_eq_true less)
    obtain ⟨j, L', τ', goes, adds, input, y, caps, rfl, hy, hc, newY, newCaps, ne⟩ := gets x.dst (x.below.map F.frame)
    have comes := (comes_of_goes goes dh dk).comes
    have grows : Grows dτ τ' := adds.grows
    obtain ⟨cy, hcy, onlyY⟩ := cell_of hy
    obtain ⟨cc, hcc, onlyC⟩ := cell_of (kind := n%"List") (fields := []) hc
    have inside {r : Ref} {c : Cell} (hr : τ'.cell? r = some c) : r < τ'.size := by
      refine Nat.lt_of_not_le fun hle => ?_
      rw [show τ'.cell? r = none from Memory.get?_none _ hle] at hr; cases hr
    have fresh : Fresh F a.store.size dτ.size τ'.size [y, caps] := {
      grows := grows.size
      old := fun r hr => hfill.addr_lt hr
      new := fun r hr => by
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨newY.behind, inside hcy⟩
        · rw [List.mem_singleton.1 hr]; exact ⟨newCaps.behind, inside hcc⟩
      apart := List.nodup_cons.2 ⟨fun h => ne (List.mem_singleton.1 h), List.nodup_cons.2 ⟨List.not_mem_nil, .nil⟩⟩
      alone := plain.shared }
    let cells := x.cells a.store.size
    obtain ⟨m, hmark⟩ : ∃ m : Marked, m = some (a.store.size, ⟨.list input, rfl⟩) := ⟨_, rfl⟩
    have isMark (i : Nat) (t : Thing sorts) (e : m = some (i, t)) : K.marks i = .anything := by rw [hmark] at e; cases e; exact hm
    have agree : Agree K a.store.size F (F.more fresh k [] cells m) := more_agree fresh plain (fun r hr => hr.elim (below r) fun h => Nat.lt_of_lt_of_le h size) (fun i t e => by
      rw [hmark] at e; cases e; rw [hm]; show Nat.blt a.store.size a.store.size = false; rw [Bool.eq_false_iff]; intro lt; exact Nat.lt_irrefl _ (Nat.blt_eq.mp lt)) hK.unknown_ne
    have knows := more_knows (p := p) (answers := Intl.Zones.answers p) (m := m) (shapes := []) (us := []) (cells := cells) fresh plain hK closed below isMark rfl (fun _ _ _ h => by cases h)
    have places := more_places (sym := id) (us := []) (cells := cells) (m := m) (k := k) fresh plain fun _ _ h => by cases h
    have a₀ : (F.more fresh k [] cells m).addr a.store.size = y := places.addr 0 y rfl
    have a₁ : (F.more fresh k [] cells m).addr (a.store.size + 1) = caps := places.addr 1 caps rfl
    have hidden : (F.more fresh k [] cells m).val (mark a.store.size) = .list input := (F.more fresh k [] cells m).val_mark (w := ⟨.list input, rfl⟩) (by
      show (match m with | some (i, t) => if a.store.size = i then some t else F.marks a.store.size | none => F.marks a.store.size) = _
      rw [hmark]; exact ite_eq_left rfl)
    generalize hG : F.more fresh k [] cells m = G at agree knows places a₀ a₁ hidden
    have same {v : Val sorts} (h : K.within 0 v = true) : F.val v = G.val v := agree.val (Knowledge.within_mono (.refl K) (Nat.zero_le _) h)
    have all : AllFilled G τ' a.store.size cells := by
      intro i o ho
      match i, ho with
      | 0, ho =>
        cases ho
        rw [Nat.add_zero, a₀, hcy]
        refine .some { kind := onlyY.kind, fields := ?_, elems := onlyY.elems, props := by rw [onlyY.props]; exact .none, bindings := by rw [onlyY.bindings]; rfl, suspended := onlyY.suspended,
                       keys := fun _ hp => by cases hp }
        have said : G.secret a.store.size = false := places.secret 0 (show 0 < 2 by decide)
        rw [others_none (Filling.hidden_none (F := G) said), others_none (Filling.hidden_none (F := G) said), onlyY.fields]
        simp only [Filling.fields, List.map_cons, List.map_nil, hidden, Filling.val, a₁]
        rw [← same is.lasting.2, v.next]; rfl
      | 1, ho => cases ho; rw [a₁, hcc]; exact .some (list_filled onlyC)
      | _ + 2, ho => cases ho
    have knows_ : x.knows K k a = K.more a.store.size k cells [] := by unfold Look.knows; rw [found]
    have after : x.after a = { a with
        frames := .alg n%"RegExpBuiltinExec" 95 (behind (setLocal x.locals 11 (mark a.store.size)) x.place a.store.size) x.dst :: x.below
        store := grown a.store (cells.map (·.cell)) } := by unfold Look.after; rw [found]
    rw [knows_, after]
    have less_ := more_less K a.store.size k cells []
    refine ⟨_, G, comes, ⟨knows.1, knows.2, ?_, fun r hr => more_below (shapes := []) below r hr, fun r hr => more_above (shapes := []) above begins r hr, begins, marks, ?_,
      hctx.trans (context_agree agree hw.context), hag.trans (agree.addr _ hw.agent), ?_, logged agree j, hjobs.agree agree hw.jobs, hidle⟩, ⟨less_.shape, fun r hr => agree.sym r (.inl hr)⟩⟩
    · show Plain G (grown a.store _).size
      rw [grown_size, List.length_map, ← hG]; exact more_plain fresh plain
    · show (.alg n%"RegExpBuiltinExec" 95 _ x.dst :: x.below.map F.frame : List (Frame sorts)) = _
      have e : F.locals x.locals = G.locals x.locals := by have e := agree.frame hfr; injection e
      have locals_ : behind (setLocal (F.locals x.locals) 11 (.list input)) (Prim.nat (M := Page.M p) (firstOf x.set.chars ((Page.M p).strUnits t))) y =
          G.locals (behind (setLocal x.locals 11 (mark a.store.size)) x.place a.store.size) := by
        have here : (.record y : Val sorts) = G.val (.record a.store.size) := congrArg Val.record a₀.symm
        unfold behind
        rw [← v.place, same is.lasting.1, e, ← hidden, here, ← G.setLocal_locals, ← G.setLocal_locals, ← G.setLocal_locals, ← G.setLocal_locals, ← G.setLocal_locals, ← G.setLocal_locals]; rfl
      rw [List.map_cons, agree.frames hbelow]
      exact congrArg (fun L : Array (Val sorts) => Frame.alg n%"RegExpBuiltinExec" 95 L x.dst :: x.below.map G.frame) locals_
    · rw [← hG] at all agree ⊢
      exact more_filled hfill grows hw.store fresh agree rfl all
  · -- there is none: `exec` returns null
    have found : x.found = false := v.found.trans (decide_eq_false (by omega))
    obtain ⟨f, pc, L, dst, fs, hb⟩ := is.below
    rw [hb] at hbelow ⊢
    obtain ⟨j, w, τ', goes, adds, rfl⟩ := ends (fun _ => True) x.dst f pc (F.locals L) dst (fs.map F.frame) trivial
    have comes := (comes_of_goes goes dh dk).comes
    obtain ⟨G, hG, hA, hR⟩ := Filled.later (K := K) hfill adds.grows hw.store hK.unknown_ne
    have knows : x.knows K k a = K := by unfold Look.knows; rw [found]
    have after : x.after a = { a with frames := .alg f pc (setLocal L x.dst (.normal .null)) dst :: fs } := by unfold Look.after; rw [found, hb]
    rw [knows, after]
    refine ⟨_, G, comes, ⟨hK.moved closed hG, closed, plain.moved hG (Nat.le_refl _), below, above, begins, marks, ?_, hctx.trans (context_agree hA hw.context), hag.trans (hA.addr _ hw.agent), hR,
      logged hA j, hjobs.agree hA hw.jobs, hidle⟩, .moved hG hK.unknown_ne⟩
    rw [List.all_cons, Bool.and_eq_true] at hbelow
    have e : F.locals L = G.locals L := by have e := hA.frame hbelow.1; injection e
    show (.alg f pc (setLocal (F.locals L) x.dst (.normal .null)) dst :: fs.map F.frame : List (Frame sorts)) = _
    rw [List.map_cons, hA.frames hbelow.2, Filling.frame, ← G.setLocal_locals, e]; rfl

end

end Facts.Answers
