import ReactDom.Renders

/-!
# A render doesn't look at the numbers of the nodes

Two roots of React whose fibers are the same but for the numbers of their nodes ask for the same in every later render, but for these numbers (`theorem renders_alike`). So it doesn't matter who has
made the nodes, React or the parser of a browser. And React never speaks of a node that it has no fiber for (`theorem render_known`).
-/

namespace ReactDom.Page

/-- An operation with other numbers for the nodes. -/
def Op.renumber (σ : Nat → Nat) : Op → Op
  | .createElement n tag => .createElement (σ n) tag
  | .createText n s => .createText (σ n) s
  | .append p n => .append (σ p) (σ n)
  | .insertBefore p n b => .insertBefore (σ p) (σ n) (σ b)
  | .remove p n => .remove (σ p) (σ n)
  | .change n c => .change (σ n) c
  | .content n s => .content (σ n) s
  | .data n s => .data (σ n) s

mutual
/-- What the next render sees of a fiber, with other numbers for the nodes. What the last render had to do for it is done. -/
def Fiber.seen (σ : Nat → Nat) : Fiber → Fiber
  | .text p n data _ => .text { p with isPlaced := false } (σ n) data none
  | .element p n tag props _ _ children => .element { p with isPlaced := false } (σ n) tag props none [] (seenAll σ children)
  | .fragment p _ _ children => .fragment { p with isPlaced := false } false [] (seenAll σ children)
def seenAll (σ : Nat → Nat) : List Fiber → List Fiber
  | [] => []
  | f :: fs => f.seen σ :: seenAll σ fs
end

theorem seenAll_is (σ : Nat → Nat) : ∀ fs : List Fiber, seenAll σ fs = fs.map (Fiber.seen σ)
  | [] => rfl
  | f :: fs => by unfold seenAll; rw [seenAll_is σ fs]; rfl

/-! ## The search for fibers that stay -/

/-- The search looks at nothing but this. -/
structure Keeps (g : Fiber → Fiber) : Prop where
  index : ∀ f, (g f).at_.index = f.at_.index
  key : ∀ f, (g f).at_.key = f.at_.key
  form : ∀ f, (g f).form = f.form

theorem seen_keeps (σ : Nat → Nat) : Keeps (Fiber.seen σ) := by constructor <;> intro f <;> cases f <;> (unfold Fiber.seen; rfl)

def Plan.with (g : Fiber → Fiber) (p : Plan) : Plan := { p with old := p.old.map g }

variable {g : Fiber → Fiber}

theorem nameOf_keeps (k : Keeps g) (f : Fiber) : nameOf (g f) = nameOf f := by unfold nameOf; rw [k.key, k.index]

theorem remember_map (k : Keeps g) (f : Fiber) : ∀ gs : List Fiber, remember (g f) (gs.map g) = (remember f gs).map g
  | [] => rfl
  | h :: gs => by
    rw [List.map_cons]; unfold remember
    rw [nameOf_keeps k, nameOf_keeps k, remember_map k f gs]
    split <;> rfl

theorem mapRemaining_map (k : Keeps g) (old : List Fiber) : mapRemainingChildren (old.map g) = (mapRemainingChildren old).map g := by
  have all : ∀ (old gs : List Fiber), (old.map g).foldl (fun gs f => remember f gs) (gs.map g) = (old.foldl (fun gs f => remember f gs) gs).map g := by
    intro old
    induction old with
    | nil => intro _; rfl
    | cons f old ih => intro gs; rw [List.map_cons, List.foldl_cons, List.foldl_cons, remember_map k, ih]
  exact all old []

theorem lookFor_map (k : Keeps g) (rest : List Fiber) (name : Nat ⊕ Units) (form : Form) : lookFor (rest.map g) name form = (lookFor rest name form).map g := by
  unfold lookFor
  rw [List.find?_map]
  congr 2
  funext f; simp only [Function.comp, nameOf_keeps k, k.form]

theorem takeOut_map (k : Keeps g) (rest : List Fiber) (name : Nat ⊕ Units) (old : Option Fiber) : takeOut (rest.map g) name (old.map g) = (takeOut rest name old).map g := by
  cases old with
  | none => rfl
  | some f =>
    show (rest.map g).filter _ = (rest.filter _).map g
    rw [List.filter_map]
    congr 2
    funext f; simp only [Function.comp, nameOf_keeps k]

theorem placeChild_map (k : Keeps g) (tracks : Bool) (old : Option Fiber) (last index : Nat) :
    placeChild tracks (old.map g) last index = ((placeChild tracks old last index).1.with g, (placeChild tracks old last index).2) := by
  cases old with
  | none => rfl
  | some f =>
    by_cases h : f.at_.index < last
    · rw [place_moved h, Option.map_some, place_moved (by rw [k.index]; exact h)]; rfl
    · rw [place_stays h, Option.map_some, place_stays (by rw [k.index]; exact h), k.index]; rfl

theorem fromMap_map (k : Keeps g) (tracks : Bool) : ∀ (ts : List Tree) (rest : List Fiber) (last index : Nat),
    fromMap tracks (rest.map g) last index ts = ((fromMap tracks rest last index ts).1.map (Option.map (Plan.with g)), (fromMap tracks rest last index ts).2.map g)
  | [], _, _, _ => rfl
  | t :: ts, rest, last, index => by
    unfold fromMap
    cases formOf t with
    | none => simp only [fromMap_map k tracks ts, List.map_cons, Option.map_none]
    | some fk => simp only [lookFor_map k, placeChild_map k, takeOut_map k, fromMap_map k tracks ts, List.map_cons, Option.map_some]

theorem nextOld_map (k : Keeps g) (index : Nat) (f : Fiber) (old : List Fiber) : nextOld index (g f) (old.map g) = ((nextOld index f old).1.map g, (nextOld index f old).2.map g) := by
  unfold nextOld; rw [k.index]; split <;> rfl

theorem outOf_map (here stays : Option Fiber) : outOf (here.map g) (stays.map g) = (outOf here stays).map g := by
  unfold outOf; rw [Option.isNone_map]; cases stays.isNone <;> cases here <;> rfl

theorem inOrder_map (k : Keeps g) (tracks : Bool) : ∀ (ts : List Tree) (old : List Fiber) (last index : Nat),
    inOrder tracks last index (old.map g) ts = ((inOrder tracks last index old ts).1.map (Option.map (Plan.with g)), (inOrder tracks last index old ts).2.map g)
  | [], old, last, index => by simp only [inOrder]; rfl
  | t :: ts, [], last, index => by simp only [List.map_nil, inOrder]; exact fromMap_map k tracks (t :: ts) [] last index
  | t :: ts, f :: old, last, index => by
    have byKey := fromMap_map k tracks (t :: ts) (mapRemainingChildren (f :: old)) last index
    rw [← mapRemaining_map k, List.map_cons] at byKey
    rw [List.map_cons]
    unfold inOrder
    cases formOf t with
    | none => exact byKey
    | some fk =>
      obtain ⟨form, key⟩ := fk
      have keys : ((nextOld index f old).1.map g).bind (·.at_.key) = (nextOld index f old).1.bind (·.at_.key) := by cases (nextOld index f old).1 <;> simp [k.key]
      have stays : ((nextOld index f old).1.map g).filter (·.form == form) = ((nextOld index f old).1.filter (·.form == form)).map g := by
        cases (nextOld index f old).1 with
        | none => rfl
        | some h => simp only [Option.map_some, Option.filter, k.form]; split <;> rfl
      simp only [nextOld_map k, keys]
      split
      · simp only [stays, placeChild_map k, inOrder_map k tracks ts, outOf_map, List.map_append, List.map_cons, Option.map_some]
      · exact byKey

theorem single_map (k : Keeps g) (tracks : Bool) (old : List Fiber) (t : Tree) : single tracks (old.map g) t = ((single tracks old t).1.map (Plan.with g), (single tracks old t).2.map g) := by
  unfold single
  cases formOf t with
  | none => rfl
  | some fk =>
    obtain ⟨form, key⟩ := fk
    have drop : (old.map g).dropWhile (·.at_.key != key) = (old.dropWhile (·.at_.key != key)).map g := by
      rw [List.dropWhile_map]; congr 2; funext f; simp only [Function.comp, k.key]
    have take : (old.map g).takeWhile (·.at_.key != key) = (old.takeWhile (·.at_.key != key)).map g := by
      rw [List.takeWhile_map]; congr 2; funext f; simp only [Function.comp, k.key]
    cases form with
    | text =>
      cases old with
      | nil => rfl
      | cons f rest => simp only [List.map_cons, k.form]; split <;> rfl
    | element | fragment =>
      simp only [drop, take]
      cases old.dropWhile (·.at_.key != key) with
      | nil => rfl
      | cons f rest => simp only [List.map_cons, k.form]; split <;> simp [Plan.with]

/-! ## Operations with other numbers -/

variable {σ : Nat → Nat}

theorem putOp_renumber (p : Nat) (b : Option Nat) (n : Nat) : putOp (σ p) (b.map σ) (σ n) = (putOp p b n).renumber σ := by cases b <;> rfl

theorem placing_renumber (p : Nat) (b : Option Nat) (isPlaced : Bool) (ns : List Nat) : placing (σ p) (b.map σ) isPlaced (ns.map σ) = (placing p b isPlaced ns).map (Op.renumber σ) := by
  unfold placing
  cases isPlaced with
  | true => simp only [ite_true, List.map_map]; exact List.map_congr_left fun n _ => putOp_renumber p b n
  | false => rfl

theorem updates_renumber (n : Nat) (tag : Units) (last next : Props) : updates (σ n) tag last next = (updates n tag last next).map (Op.renumber σ) := by
  unfold updates contentChange
  rw [List.map_append, List.map_map]
  congr 1
  cases next.only with
  | none => rfl
  | some v => simp only; split
              · rfl
              · cases v.text? <;> rfl

theorem reset_renumber (n : Nat) (last next : Props) : reset (σ n) last next = (reset n last next).map (Op.renumber σ) := by unfold reset; split <;> rfl

mutual
theorem Fiber.hosts_seen (σ : Nat → Nat) : ∀ f : Fiber, (f.seen σ).hosts = f.hosts.map σ
  | .text .. | .element .. => by unfold Fiber.seen Fiber.hosts; rfl
  | .fragment _ _ _ children => by unfold Fiber.seen Fiber.hosts; exact hostsOf_seen σ children
theorem hostsOf_seen (σ : Nat → Nat) : ∀ fs : List Fiber, hostsOf (seenAll σ fs) = (hostsOf fs).map σ
  | [] => rfl
  | f :: fs => by unfold seenAll hostsOf; rw [f.hosts_seen σ, hostsOf_seen σ fs, List.map_append]
end

mutual
theorem Fiber.live_seen (σ : Nat → Nat) : ∀ f : Fiber, (f.seen σ).live = f.live.map σ
  | .text .. => by unfold Fiber.seen Fiber.live; rfl
  | .element _ _ _ _ _ _ children => by unfold Fiber.seen Fiber.live; rw [liveOf_seen σ children]; rfl
  | .fragment _ _ _ children => by unfold Fiber.seen Fiber.live; exact liveOf_seen σ children
theorem liveOf_seen (σ : Nat → Nat) : ∀ fs : List Fiber, liveOf (seenAll σ fs) = (liveOf fs).map σ
  | [] => rfl
  | f :: fs => by unfold seenAll liveOf; rw [f.live_seen σ, liveOf_seen σ fs, List.map_append]
end

/-- Fibers on one page and on another one, where the nodes have other numbers. -/
def Twins (σ : Nat → Nat) (fs gs : List Fiber) : Prop := gs.map (Fiber.seen id) = fs.map (Fiber.seen σ)

theorem Twins.hosts {fs gs : List Fiber} (h : Twins σ fs gs) : hostsOf gs = (hostsOf fs).map σ := by
  have a := hostsOf_seen id gs
  rw [seenAll_is, h, ← seenAll_is, hostsOf_seen] at a
  simpa using a.symm

theorem Twins.live {fs gs : List Fiber} (h : Twins σ fs gs) : liveOf gs = (liveOf fs).map σ := by
  have a := liveOf_seen id gs
  rw [seenAll_is, h, ← seenAll_is, liveOf_seen] at a
  simpa using a.symm

theorem Twins.append {fs gs fs' gs' : List Fiber} (h : Twins σ fs gs) (h' : Twins σ fs' gs') : Twins σ (fs ++ fs') (gs ++ gs') := by
  unfold Twins at *; rw [List.map_append, List.map_append, h, h']

theorem Twins.isEmpty {fs gs : List Fiber} (h : Twins σ fs gs) : gs.isEmpty = fs.isEmpty := by
  have := congrArg List.length h
  simp only [List.length_map] at this
  cases fs <;> cases gs <;> simp_all

theorem removals_renumber {p : Nat} {fs gs : List Fiber} (h : Twins σ fs gs) : removals (σ p) gs = (removals p fs).map (Op.renumber σ) := by
  unfold removals; rw [h.hosts, List.map_map, List.map_map]; rfl

theorem newElement_renumber (n : Nat) (tag : Units) (props : Props) {fs gs : List Fiber} (h : Twins σ fs gs) : newElement (σ n) tag props gs = (newElement n tag props fs).map (Op.renumber σ) := by
  unfold newElement contentOps
  rw [h.hosts]
  cases props.only.bind Value.text? <;> simp [Op.renumber, Function.comp_def]

theorem stableOf_append (fs gs : List Fiber) : stableOf (fs ++ gs) = (stableOf fs).or (stableOf gs) := by
  rw [stableOf_head, stableOf_head, stableOf_head, stayOf_append, List.head?_append]

theorem commitAll_cons (p : Nat) (b : Option Nat) (f : Fiber) (fs : List Fiber) : commitAll p b (f :: fs) = commit p ((stableOf fs).or b) f ++ commitAll p b fs := by conv => lhs; unfold commitAll

theorem commitAll_append (p : Nat) (b : Option Nat) (gs : List Fiber) : ∀ fs : List Fiber, commitAll p b (fs ++ gs) = commitAll p ((stableOf gs).or b) fs ++ commitAll p b gs
  | [] => rfl
  | f :: fs => by rw [List.cons_append, commitAll_cons, commitAll_cons, commitAll_append p b gs fs, stableOf_append, Option.or_assoc, List.append_assoc]

/-! ## The first pass -/

/-- The next numbers on both pages belong together. -/
def Follows (σ : Nat → Nat) (m₁ m₂ : Nat) : Prop := ∀ k, σ (m₁ + k) = m₂ + k

theorem Follows.more {m₁ m₂ : Nat} (h : Follows σ m₁ m₂) (j : Nat) : Follows σ (m₁ + j) (m₂ + j) := fun k => by rw [Nat.add_assoc, Nat.add_assoc]; exact h (j + k)

/-- The first pass gives the same fibers for both pages and asks for the same, and the second pass does, too. -/
structure Alike (σ : Nat → Nat) (m₁ m₂ : Made) (fs₁ fs₂ : List Fiber) (n₁ n₂ : Made) : Prop where
  seen : Twins σ fs₁ fs₂
  made : ∃ ops j, n₁ = ⟨m₁.ops ++ ops, m₁.next + j⟩ ∧ n₂ = ⟨m₂.ops ++ ops.map (Op.renumber σ), m₂.next + j⟩
  stable : stableOf fs₂ = (stableOf fs₁).map σ
  commits : ∀ p b, commitAll (σ p) (b.map σ) fs₂ = (commitAll p b fs₁).map (Op.renumber σ)

theorem Alike.nil (m₁ m₂ : Made) : Alike σ m₁ m₂ [] [] m₁ m₂ := ⟨rfl, ⟨[], 0, by simp, by simp⟩, rfl, fun _ _ => by unfold commitAll; rfl⟩

theorem Alike.follows {m₁ m₂ n₁ n₂ : Made} {fs₁ fs₂ : List Fiber} (h : Alike σ m₁ m₂ fs₁ fs₂ n₁ n₂) (f : Follows σ m₁.next m₂.next) : Follows σ n₁.next n₂.next := by
  obtain ⟨ops, j, rfl, rfl⟩ := h.made; exact f.more j

theorem Alike.append {m₁ m₂ n₁ n₂ k₁ k₂ : Made} {fs₁ fs₂ gs₁ gs₂ : List Fiber} (h : Alike σ m₁ m₂ fs₁ fs₂ n₁ n₂) (h' : Alike σ n₁ n₂ gs₁ gs₂ k₁ k₂) :
    Alike σ m₁ m₂ (fs₁ ++ gs₁) (fs₂ ++ gs₂) k₁ k₂ := by
  refine ⟨h.seen.append h'.seen, ?_, ?_, fun p b => ?_⟩
  · obtain ⟨ops, j, rfl, rfl⟩ := h.made
    obtain ⟨ops', j', rfl, rfl⟩ := h'.made
    exact ⟨ops ++ ops', j + j', by simp [Nat.add_assoc], by simp [Nat.add_assoc]⟩
  · rw [stableOf_append, stableOf_append, h.stable, h'.stable]; cases stableOf fs₁ <;> rfl
  · rw [commitAll_append, commitAll_append, h'.stable, h'.commits, List.map_append, ← h.commits]
    cases stableOf gs₁ <;> rfl

/-- The same for one fiber. -/
theorem Alike.one {m₁ m₂ n₁ n₂ : Made} {f₁ f₂ : Fiber} (seen : f₂.seen id = f₁.seen σ) (made : ∃ ops j, n₁ = ⟨m₁.ops ++ ops, m₁.next + j⟩ ∧ n₂ = ⟨m₂.ops ++ ops.map (Op.renumber σ), m₂.next + j⟩)
    (stable : f₂.stable? = f₁.stable?.map σ) (commits : ∀ p b, commit (σ p) (b.map σ) f₂ = (commit p b f₁).map (Op.renumber σ)) : Alike σ m₁ m₂ [f₁] [f₂] n₁ n₂ := by
  refine ⟨by simp [Twins, seen], made, ?_, fun p b => ?_⟩
  · simp [stableOf, stable]
  · simp [commitAll, stableOf, commits]

/-- What becomes of the same child on both pages. -/
def SamePlan (σ : Nat → Nat) (p₁ p₂ : Option Plan) : Prop := p₂.map (Plan.with (Fiber.seen id)) = p₁.map (Plan.with (Fiber.seen σ))
def SamePlans (σ : Nat → Nat) (ps₁ ps₂ : List (Option Plan)) : Prop := ps₂.map (Option.map (Plan.with (Fiber.seen id))) = ps₁.map (Option.map (Plan.with (Fiber.seen σ)))

theorem inOrder_twins {old₁ old₂ : List Fiber} (h : Twins σ old₁ old₂) (tracks : Bool) (ts : List Tree) :
    SamePlans σ (inOrder tracks 0 0 old₁ ts).1 (inOrder tracks 0 0 old₂ ts).1 ∧ Twins σ (inOrder tracks 0 0 old₁ ts).2 (inOrder tracks 0 0 old₂ ts).2 := by
  have a := inOrder_map (seen_keeps id) tracks ts old₂ 0 0
  have b := inOrder_map (seen_keeps σ) tracks ts old₁ 0 0
  rw [show old₂.map (Fiber.seen id) = old₁.map (Fiber.seen σ) from h, b] at a
  exact ⟨(congrArg Prod.fst a).symm, (congrArg Prod.snd a).symm⟩

theorem single_twins {old₁ old₂ : List Fiber} (h : Twins σ old₁ old₂) (tracks : Bool) (t : Tree) :
    SamePlan σ (single tracks old₁ t).1 (single tracks old₂ t).1 ∧ Twins σ (single tracks old₁ t).2 (single tracks old₂ t).2 := by
  have a := single_map (seen_keeps id) tracks old₂ t
  have b := single_map (seen_keeps σ) tracks old₁ t
  rw [show old₂.map (Fiber.seen id) = old₁.map (Fiber.seen σ) from h, b] at a
  exact ⟨(congrArg Prod.fst a).symm, (congrArg Prod.snd a).symm⟩

/-- The fibers of before for the same child on both pages. -/
inductive SameOld (σ : Nat → Nat) : Option Fiber → Option Fiber → Prop where
  | none : SameOld σ none none
  | text {p q : Place} {n : Nat} {data : Units} {o o' : Option Units} : SameOld σ (some (.text p n data o)) (some (.text q (σ n) data o'))
  | element {p q : Place} {n : Nat} {tag : Units} {props : Props} {o o' : Option Props} {gone gone' cs cs' : List Fiber} (inner : Twins σ cs cs') :
    SameOld σ (some (.element p n tag props o gone cs)) (some (.element q (σ n) tag props o' gone' cs'))
  | fragment {p q : Place} {b b' : Bool} {gone gone' cs cs' : List Fiber} (inner : Twins σ cs cs') : SameOld σ (some (.fragment p b gone cs)) (some (.fragment q b' gone' cs'))

theorem sameOld_of {old₁ old₂ : Option Fiber} (h : old₂.map (Fiber.seen id) = old₁.map (Fiber.seen σ)) : SameOld σ old₁ old₂ := by
  cases old₁ with
  | none => cases old₂ with
    | none => exact .none
    | some => cases h
  | some f => cases old₂ with
    | none => cases h
    | some g =>
      have h := Option.some.inj h
      cases f <;> cases g <;> unfold Fiber.seen at h <;> injection h
      · next _ a b _ => cases a; cases b; exact .text
      · next _ a b c _ _ d => cases a; cases b; cases c; exact .element (by rw [seenAll_is, seenAll_is] at d; exact d)
      · next _ _ _ d => exact .fragment (by rw [seenAll_is, seenAll_is] at d; exact d)

theorem SameOld.isSome {old₁ old₂ : Option Fiber} (h : SameOld σ old₁ old₂) : old₂.isSome = old₁.isSome := by cases h <;> rfl

theorem SameOld.children {old₁ old₂ : Option Fiber} (h : SameOld σ old₁ old₂) : Twins σ (old₁.elim [] Fiber.children) (old₂.elim [] Fiber.children) := by
  cases h with
  | none | text => exact rfl
  | element inner | fragment inner => exact inner

theorem text_alike {m₁ m₂ : Made} {old₁ old₂ : Option Fiber} (h : SameOld σ old₁ old₂) (f : Follows σ m₁.next m₂.next) (at_ : Place) (s : Units) :
    let of (old : Option Fiber) (m : Made) : Option Fiber × Made := match old with
      | some (.text _ node data _) => (some (.text at_ node s (some data)), m)
      | _ => (some (.text at_ m.next s none), { ops := m.ops ++ [.createText m.next s], next := m.next + 1 })
    Alike σ m₁ m₂ (of old₁ m₁).1.toList (of old₂ m₂).1.toList (of old₁ m₁).2 (of old₂ m₂).2 := by
  have new : Alike σ m₁ m₂ [.text at_ m₁.next s none] [.text at_ m₂.next s none]
      { ops := m₁.ops ++ [.createText m₁.next s], next := m₁.next + 1 } { ops := m₂.ops ++ [.createText m₂.next s], next := m₂.next + 1 } := by
    have e : m₂.next = σ m₁.next := (f 0).symm
    refine .one (by unfold Fiber.seen; rw [e]; rfl) ⟨[.createText m₁.next s], 1, rfl, by rw [e]; rfl⟩ ?_ fun p b => ?_
    · unfold Fiber.stable?; rw [e]; split <;> rfl
    · unfold commit; rw [e]; exact placing_renumber p b at_.isPlaced [m₁.next]
  cases h with
  | none | element | fragment => exact new
  | @text p q n data o o' =>
    refine .one (by unfold Fiber.seen; rfl) ⟨[], 0, by simp, by simp⟩ ?_ fun p b => ?_
    · unfold Fiber.stable?; split <;> rfl
    · unfold commit; rw [List.map_append, ← placing_renumber p b at_.isPlaced [n]]; split <;> rfl

theorem fragment_alike {m₁ m₂ n₁ n₂ : Made} {fs₁ fs₂ gone₁ gone₂ : List Fiber} (h : Alike σ m₁ m₂ fs₁ fs₂ n₁ n₂) (gone : Twins σ gone₁ gone₂) (at_ : Place) (isNew : Bool) :
    Alike σ m₁ m₂ [.fragment at_ isNew gone₁ fs₁] [.fragment at_ isNew gone₂ fs₂] n₁ n₂ := by
  refine .one (by unfold Fiber.seen; rw [seenAll_is, seenAll_is, h.seen]) h.made ?_ fun p b => ?_
  · unfold Fiber.stable?; split
    · rfl
    · exact h.stable
  · unfold commit; rw [removals_renumber gone, h.commits, h.seen.hosts, placing_renumber, List.map_append, List.map_append]

theorem newElement_alike {m₁ m₂ n₁ n₂ : Made} {fs₁ fs₂ : List Fiber} (h : Alike σ m₁ m₂ fs₁ fs₂ n₁ n₂) (f : Follows σ m₁.next m₂.next) (at_ : Place) (tag : Units) (props : Props) :
    Alike σ m₁ m₂ [.element at_ n₁.next tag props none [] fs₁] [.element at_ n₂.next tag props none [] fs₂] { ops := n₁.ops ++ newElement n₁.next tag props fs₁, next := n₁.next + 1 }
      { ops := n₂.ops ++ newElement n₂.next tag props fs₂, next := n₂.next + 1 } := by
  have e : n₂.next = σ n₁.next := (h.follows f 0).symm
  refine .one (by unfold Fiber.seen; rw [seenAll_is, seenAll_is, h.seen, e]; rfl) ?_ ?_ fun p b => ?_
  · rw [e, newElement_renumber n₁.next tag props h.seen, ← e]
    obtain ⟨ops, j, rfl, rfl⟩ := h.made
    exact ⟨ops ++ newElement (m₁.next + j) tag props fs₁, j + 1, by simp [Nat.add_assoc], by simp [Nat.add_assoc]⟩
  · unfold Fiber.stable?; rw [e]; split <;> rfl
  · unfold commit; rw [e]; exact placing_renumber p b at_.isPlaced [n₁.next]

theorem oldElement_alike {m₁ m₂ n₁ n₂ : Made} {fs₁ fs₂ gone₁ gone₂ : List Fiber} (h : Alike σ m₁ m₂ fs₁ fs₂ n₁ n₂) (gone : Twins σ gone₁ gone₂) (at_ : Place) (n : Nat) (tag : Units)
    (props last : Props) : Alike σ m₁ m₂ [.element at_ n tag props (some last) gone₁ fs₁] [.element at_ (σ n) tag props (some last) gone₂ fs₂] n₁ n₂ := by
  refine .one (by unfold Fiber.seen; rw [seenAll_is, seenAll_is, h.seen]; rfl) h.made ?_ fun p b => ?_
  · unfold Fiber.stable?; split <;> rfl
  · have put := placing_renumber (σ := σ) p b at_.isPlaced [n]
    unfold commit
    rw [h.seen.isEmpty, removals_renumber gone, reset_renumber, updates_renumber, ← List.map_singleton, put]
    have inner : commitAll (σ n) none fs₂ = (commitAll n none fs₁).map (Op.renumber σ) := h.commits n none
    split
    · simp only [List.map_append]
    · rw [inner]; simp only [List.map_append]

mutual
theorem fiber_alike : ∀ (t : Tree) (p₁ p₂ : Option Plan) (m₁ m₂ : Made), SamePlan σ p₁ p₂ → Follows σ m₁.next m₂.next →
    Alike σ m₁ m₂ (fiber p₁ t m₁).1.toList (fiber p₂ t m₂).1.toList (fiber p₁ t m₁).2 (fiber p₂ t m₂).2
  | t, none, none, m₁, m₂, _, _ => by unfold fiber; exact .nil m₁ m₂
  | _, none, some _, _, _, h, _ => nomatch h
  | _, some _, none, _, _, h, _ => nomatch h
  | t, some ⟨index, old₁, isPlaced⟩, some ⟨index', old₂, isPlaced'⟩, m₁, m₂, h, f => by
    have h := Option.some.inj h
    injection h with i o s
    subst i; subst s
    have o := sameOld_of o
    cases t with
    | nothing | bool => unfold fiber; exact .nil m₁ m₂
    | text s => unfold fiber; exact text_alike o f _ s
    | number x => unfold fiber; exact text_alike o f _ (numberText x)
    | list ts =>
      have := items_alike ts (old₁.isSome) _ _ m₁ m₂ o.children f
      unfold fiber
      simp only [o.isSome, Option.toList_some]
      rw [show old₂.isNone = old₁.isNone by rw [← Option.not_isSome, ← Option.not_isSome, o.isSome]]
      exact fragment_alike this.1 this.2 _ _
    | fragment key content =>
      have := children_alike content (old₁.isSome) _ _ m₁ m₂ o.children f
      unfold fiber
      simp only [o.isSome, Option.toList_some]
      rw [show old₂.isNone = old₁.isNone by rw [← Option.not_isSome, ← Option.not_isSome, o.isSome]]
      exact fragment_alike this.1 this.2 _ _
    | element tag key attributes content =>
      have inner := children_alike content (old₁.isSome) _ _ m₁ m₂ o.children f
      unfold fiber
      simp only [o.isSome]
      cases (onlyOf content).isSome with
      | true =>
        simp only [ite_true]
        cases o with
        | none | text | fragment => exact newElement_alike (.nil m₁ m₂) f _ tag _
        | element was => exact oldElement_alike (.nil m₁ m₂) was _ _ tag _ _
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases o with
        | none | text | fragment => exact newElement_alike inner.1 f _ tag _
        | element was => exact oldElement_alike inner.1 inner.2 _ _ tag _ _
termination_by t => (sizeOf t, 1)
theorem fibers_alike : ∀ (ts : List Tree) (ps₁ ps₂ : List (Option Plan)) (m₁ m₂ : Made), SamePlans σ ps₁ ps₂ → Follows σ m₁.next m₂.next →
    Alike σ m₁ m₂ (fibers ps₁ ts m₁).1 (fibers ps₂ ts m₂).1 (fibers ps₁ ts m₁).2 (fibers ps₂ ts m₂).2
  | [], ps₁, ps₂, m₁, m₂, _, _ => by cases ps₁ <;> cases ps₂ <;> (unfold fibers; exact .nil m₁ m₂)
  | t :: ts, [], [], m₁, m₂, _, _ => by unfold fibers; exact .nil m₁ m₂
  | _ :: _, [], _ :: _, _, _, h, _ => nomatch h
  | _ :: _, _ :: _, [], _, _, h, _ => nomatch h
  | t :: ts, p₁ :: ps₁, p₂ :: ps₂, m₁, m₂, h, f => by
    injection h with one rest
    have first := fiber_alike t p₁ p₂ m₁ m₂ one f
    unfold fibers
    exact first.append (fibers_alike ts ps₁ ps₂ _ _ rest (first.follows f))
termination_by ts => (sizeOf ts, 0)
theorem items_alike : ∀ (ts : List Tree) (tracks : Bool) (old₁ old₂ : List Fiber) (m₁ m₂ : Made), Twins σ old₁ old₂ → Follows σ m₁.next m₂.next →
    Alike σ m₁ m₂ (items tracks old₁ ts m₁).1 (items tracks old₂ ts m₂).1 (items tracks old₁ ts m₁).2.2 (items tracks old₂ ts m₂).2.2 ∧
      Twins σ (items tracks old₁ ts m₁).2.1 (items tracks old₂ ts m₂).2.1
  | ts, tracks, old₁, old₂, m₁, m₂, h, f => by
    obtain ⟨plans, gone⟩ := inOrder_twins h tracks ts
    unfold items
    exact ⟨fibers_alike ts _ _ m₁ m₂ plans f, gone⟩
termination_by ts => (sizeOf ts, 1)
theorem level_alike : ∀ (t : Tree) (tracks : Bool) (old₁ old₂ : List Fiber) (m₁ m₂ : Made), Twins σ old₁ old₂ → Follows σ m₁.next m₂.next →
    Alike σ m₁ m₂ (level tracks old₁ t m₁).1 (level tracks old₂ t m₂).1 (level tracks old₁ t m₁).2.2 (level tracks old₂ t m₂).2.2 ∧
      Twins σ (level tracks old₁ t m₁).2.1 (level tracks old₂ t m₂).2.1
  | .list ts, tracks, old₁, old₂, m₁, m₂, h, f => by unfold level; exact items_alike ts tracks old₁ old₂ m₁ m₂ h f
  | .nothing, tracks, old₁, old₂, m₁, m₂, h, f => by obtain ⟨a, b⟩ := single_twins h tracks .nothing; unfold level; exact ⟨fiber_alike .nothing _ _ m₁ m₂ a f, b⟩
  | .bool v, tracks, old₁, old₂, m₁, m₂, h, f => by obtain ⟨a, b⟩ := single_twins h tracks (.bool v); unfold level; exact ⟨fiber_alike (.bool v) _ _ m₁ m₂ a f, b⟩
  | .text s, tracks, old₁, old₂, m₁, m₂, h, f => by obtain ⟨a, b⟩ := single_twins h tracks (.text s); unfold level; exact ⟨fiber_alike (.text s) _ _ m₁ m₂ a f, b⟩
  | .number x, tracks, old₁, old₂, m₁, m₂, h, f => by obtain ⟨a, b⟩ := single_twins h tracks (.number x); unfold level; exact ⟨fiber_alike (.number x) _ _ m₁ m₂ a f, b⟩
  | .fragment k c, tracks, old₁, old₂, m₁, m₂, h, f => by obtain ⟨a, b⟩ := single_twins h tracks (.fragment k c); unfold level; exact ⟨fiber_alike (.fragment k c) _ _ m₁ m₂ a f, b⟩
  | .element a b c e, tracks, old₁, old₂, m₁, m₂, h, f => by
    obtain ⟨x, y⟩ := single_twins h tracks (.element a b c e); unfold level; exact ⟨fiber_alike (.element a b c e) _ _ m₁ m₂ x f, y⟩
termination_by t => (sizeOf t, 2)
theorem children_alike : ∀ (t : Tree) (tracks : Bool) (old₁ old₂ : List Fiber) (m₁ m₂ : Made), Twins σ old₁ old₂ → Follows σ m₁.next m₂.next →
    Alike σ m₁ m₂ (children tracks old₁ t m₁).1 (children tracks old₂ t m₂).1 (children tracks old₁ t m₁).2.2 (children tracks old₂ t m₂).2.2 ∧
      Twins σ (children tracks old₁ t m₁).2.1 (children tracks old₂ t m₂).2.1
  | .fragment none c, tracks, old₁, old₂, m₁, m₂, h, f => by unfold children; exact level_alike c tracks old₁ old₂ m₁ m₂ h f
  | .fragment (some k) c, tracks, old₁, old₂, m₁, m₂, h, f => by unfold children; exact level_alike (.fragment (some k) c) tracks old₁ old₂ m₁ m₂ h f
  | .list ts, tracks, old₁, old₂, m₁, m₂, h, f => by unfold children; exact level_alike (.list ts) tracks old₁ old₂ m₁ m₂ h f
  | .nothing, tracks, old₁, old₂, m₁, m₂, h, f => by unfold children; exact level_alike _ tracks old₁ old₂ m₁ m₂ h f
  | .bool _, tracks, old₁, old₂, m₁, m₂, h, f => by unfold children; exact level_alike _ tracks old₁ old₂ m₁ m₂ h f
  | .text _, tracks, old₁, old₂, m₁, m₂, h, f => by unfold children; exact level_alike _ tracks old₁ old₂ m₁ m₂ h f
  | .number _, tracks, old₁, old₂, m₁, m₂, h, f => by unfold children; exact level_alike _ tracks old₁ old₂ m₁ m₂ h f
  | .element a b c e, tracks, old₁, old₂, m₁, m₂, h, f => by unfold children; exact level_alike (.element a b c e) tracks old₁ old₂ m₁ m₂ h f
termination_by t => (sizeOf t, 3)
end

/-! ## Renders -/

/-- Two roots whose fibers are the same but for the numbers of the nodes. The container has the number 0 for both. -/
structure Root.Twin (σ : Nat → Nat) (root₁ root₂ : Root) : Prop where
  fibers : Twins σ root₁.fibers root₂.fibers
  next : Follows σ root₁.next root₂.next
  container : σ 0 = 0

theorem render_alike {root₁ root₂ : Root} (h : Root.Twin σ root₁ root₂) (t : Tree) :
    Root.Twin σ (root₁.render t).1 (root₂.render t).1 ∧ (root₂.render t).2 = (root₁.render t).2.map (Op.renumber σ) := by
  obtain ⟨a, gone⟩ := children_alike t true root₁.fibers root₂.fibers { ops := [], next := root₁.next } { ops := [], next := root₂.next } h.fibers h.next
  have next := a.follows h.next
  have commits : commitAll 0 none _ = _ := h.container ▸ a.commits 0 none
  have removed := removals_renumber (p := 0) gone
  rw [h.container] at removed
  obtain ⟨ops, j, e₁, e₂⟩ := a.made
  unfold Root.render
  refine ⟨⟨a.seen, next, h.container⟩, ?_⟩
  simp only [commits, removed, e₁, e₂, h.fibers.isEmpty, List.nil_append, List.map_append]
  congr 3
  split
  · simp [Op.renumber, h.container]
  · rfl

/-- What is asked of the DOM for some trees that are rendered one after the other. -/
def Root.asks (root : Root) : List Tree → List (List Op)
  | [] => []
  | t :: ts => (root.render t).2 :: (root.render t).1.asks ts

/-- spec 031 FR9: when the fibers of two roots are the same but for the numbers of the nodes, React asks for the same in all later renders, but for the numbers. -/
theorem renders_alike : ∀ (ts : List Tree) {root₁ root₂ : Root}, Root.Twin σ root₁ root₂ → root₂.asks ts = (root₁.asks ts).map (·.map (Op.renumber σ))
  | [], _, _, _ => rfl
  | t :: ts, _, _, h => by
    obtain ⟨next, e⟩ := render_alike h t
    unfold Root.asks; rw [e, renders_alike ts next]; rfl

/-! ## Which nodes React speaks of -/

def Op.nodes : Op → List Nat
  | .createElement n _ | .createText n _ | .change n _ | .content n _ | .data n _ => [n]
  | .append p n | .remove p n => [p, n]
  | .insertBefore p n b => [p, n, b]

theorem fixed_nodes {op : Op} (h : op.renumber σ = op) : ∀ n ∈ op.nodes, σ n = n := by
  cases op <;> simp_all [Op.renumber, Op.nodes]

mutual
theorem Fiber.seen_congr {τ : Nat → Nat} : ∀ {f : Fiber}, (∀ x ∈ f.live, σ x = τ x) → f.seen σ = f.seen τ
  | .text .., h => by unfold Fiber.live at h; unfold Fiber.seen; rw [h _ List.mem_cons_self]
  | .element .., h => by unfold Fiber.live at h; unfold Fiber.seen; rw [h _ List.mem_cons_self, seenAll_congr fun x hx => h x (List.mem_cons_of_mem _ hx)]
  | .fragment .., h => by unfold Fiber.live at h; unfold Fiber.seen; rw [seenAll_congr h]
theorem seenAll_congr {τ : Nat → Nat} : ∀ {fs : List Fiber}, (∀ x ∈ liveOf fs, σ x = τ x) → seenAll σ fs = seenAll τ fs
  | [], _ => rfl
  | f :: fs, h => by
    unfold liveOf at h; unfold seenAll
    rw [Fiber.seen_congr fun x hx => h x (List.mem_append_left _ hx), seenAll_congr fun x hx => h x (List.mem_append_right _ hx)]
end

theorem map_fixed {α : Type} {f : α → α} : ∀ {l : List α}, l.map f = l → ∀ x ∈ l, f x = x
  | [], _, _, h => nomatch h
  | a :: l, e, x, h => by
    injection e with e es
    rcases List.mem_cons.1 h with rfl | h
    · exact e
    · exact map_fixed es x h

/-- spec 031 FR9: a render names no nodes but the container, those of the fibers, and new ones. So a node that React has no fiber for only changes along with the element that it's in: when that goes,
or when a text becomes all that it has (`Op.content`) and takes the place of everything in it. -/
theorem render_known (root : Root) (t : Tree) {n : Nat} (some_ : n ≠ 0) (out : n ∉ liveOf root.fibers) (below : n < root.next) :
    (∀ op ∈ (root.render t).2, n ∉ op.nodes) ∧ n ∉ liveOf (root.render t).1.fibers := by
  -- it makes no difference to React when that node has another number
  let σ : Nat → Nat := fun x => if x = n then root.next else x
  have other {x : Nat} (h : x ≠ n) : σ x = x := ite_eq_right h
  have moved : σ n ≠ n := by show (if n = n then root.next else n) ≠ n; rw [ite_eq_left rfl]; omega
  have twin : Root.Twin σ root root := by
    refine ⟨?_, fun k => other (by omega), other (Ne.symm some_)⟩
    unfold Twins
    rw [← seenAll_is, ← seenAll_is]; exact seenAll_congr fun x hx => (other fun e => out (e ▸ hx)).symm
  obtain ⟨next, e⟩ := render_alike twin t
  refine ⟨fun op hop hn => moved (fixed_nodes (map_fixed e.symm op hop) n hn), fun hn => moved ?_⟩
  exact map_fixed next.fibers.live.symm n hn

theorem render_next (root : Root) (t : Tree) : root.next ≤ (root.render t).1.next := by
  obtain ⟨a, -⟩ := children_alike (σ := id) t true root.fibers root.fibers { ops := [], next := root.next } { ops := [], next := root.next } rfl fun _ => rfl
  obtain ⟨ops, j, e, -⟩ := a.made
  unfold Root.render; simp only [e]; omega

end ReactDom.Page
