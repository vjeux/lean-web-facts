import ReactDom.Dom

/-!
# The children of a node end in the order of the fibers

`commitAll` removes, moves and adds children of one node. Here is only what that does to the list of its children, without the nodes themselves (`movesAll`). React leaves the fibers that it thinks are at
their place, and puts each other one before the next of these. `theorem movesAll_right` says that this gives the list that the new fibers say, and that `insertBefore` always finds its node.
-/

namespace ReactDom.Page

/-! ## Moves -/

inductive Move where
  /-- `insertBefore`, or `appendChild` -/
  | put (n : Nat) (before : Option Nat)
  /-- `removeChild` -/
  | drop (n : Nat)

def Move.on : Move → List Nat → Option (List Nat)
  | .put n before, cs => insertAt before n (cs.erase n)
  | .drop n, cs => if n ∈ cs then some (cs.erase n) else none

def runMoves : List Move → List Nat → Option (List Nat)
  | [], cs => some cs
  | m :: ms, cs => (m.on cs).bind (runMoves ms)

theorem runMoves_append (ms ns : List Move) (cs : List Nat) : runMoves (ms ++ ns) cs = (runMoves ms cs).bind (runMoves ns) := by
  induction ms generalizing cs with
  | nil => rfl
  | cons m ms ih =>
    show (m.on cs).bind (runMoves (ms ++ ns)) = ((m.on cs).bind (runMoves ms)).bind (runMoves ns)
    cases m.on cs with
    | none => rfl
    | some _ => exact ih _

mutual
/-- What `commit` does to the children of the node around a fiber. -/
def Fiber.moves (before : Option Nat) : Fiber → List Move
  | .text p n .. | .element p n .. => if p.isPlaced then [.put n before] else []
  | .fragment p _ gone children => (hostsOf gone).map .drop ++ movesAll before children ++ (if p.isPlaced then (hostsOf children).map (.put · before) else [])
def movesAll (before : Option Nat) : List Fiber → List Move
  | [] => []
  | f :: fs => f.moves ((stableOf fs).or before) ++ movesAll before fs
end

/-! ## What becomes of each node -/

mutual
/-- The nodes that are at their place already, in order. -/
def Fiber.stay : Fiber → List Nat
  | .text p n .. | .element p n .. => if p.isPlaced then [] else [n]
  | .fragment p _ _ children => if p.isPlaced then [] else stayOf children
def stayOf : List Fiber → List Nat
  | [] => []
  | f :: fs => f.stay ++ stayOf fs
end

mutual
/-- The nodes that are on the page and have to go to another place, or away. -/
def Fiber.leave : Fiber → List Nat
  | .text p n _ old => if p.isPlaced && old.isSome then [n] else []
  | .element p n _ _ old _ _ => if p.isPlaced && old.isSome then [n] else []
  | .fragment p isNew gone children => if isNew then [] else hostsOf gone ++ leaveOf children ++ (if p.isPlaced then stayOf children else [])
def leaveOf : List Fiber → List Nat
  | [] => []
  | f :: fs => f.leave ++ leaveOf fs
end

mutual
/-- All nodes that the moves are about. -/
def Fiber.level : Fiber → List Nat
  | .text _ n .. | .element _ n .. => [n]
  | .fragment _ _ gone children => hostsOf gone ++ levelOf children
def levelOf : List Fiber → List Nat
  | [] => []
  | f :: fs => f.level ++ levelOf fs
end

mutual
/-- A part that is all new, and below another one that is put at its place. -/
def Fiber.IsFresh : Fiber → Prop
  | .text p _ _ old => p.isPlaced = false ∧ old = none
  | .element p _ _ _ old gone _ => p.isPlaced = false ∧ old = none ∧ gone = []
  | .fragment p isNew gone children => p.isPlaced = false ∧ isNew = true ∧ gone = [] ∧ AreFresh children
def AreFresh : List Fiber → Prop
  | [] => True
  | f :: fs => f.IsFresh ∧ AreFresh fs
end

mutual
/-- What is new has to be put at its place. -/
def Fiber.IsTracked : Fiber → Prop
  | .text p _ _ old => old = none → p.isPlaced = true
  | .element p _ _ _ old .. => old = none → p.isPlaced = true
  | .fragment p isNew gone children => if isNew then p.isPlaced = true ∧ gone = [] ∧ AreFresh children else AreTracked children
def AreTracked : List Fiber → Prop
  | [] => True
  | f :: fs => f.IsTracked ∧ AreTracked fs
end

mutual
theorem Fiber.stable_head : ∀ f : Fiber, f.stable? = f.stay.head?
  | .text p n .. | .element p n .. => by unfold Fiber.stable? Fiber.stay; split <;> rfl
  | .fragment p _ _ children => by unfold Fiber.stable? Fiber.stay; split <;> first | rfl | exact stableOf_head children
theorem stableOf_head : ∀ fs : List Fiber, stableOf fs = (stayOf fs).head?
  | [] => rfl
  | f :: fs => by
    unfold stableOf stayOf
    rw [f.stable_head, stableOf_head fs, List.head?_append]
end

mutual
theorem Fiber.fresh_moves : ∀ (f : Fiber) (before : Option Nat), f.IsFresh → f.moves before = []
  | .text p n .., _, h => by unfold Fiber.IsFresh at h; unfold Fiber.moves; simp [h.1]
  | .element p n .., _, h => by unfold Fiber.IsFresh at h; unfold Fiber.moves; simp [h.1]
  | .fragment p _ gone children, before, h => by
    unfold Fiber.IsFresh at h; unfold Fiber.moves
    simp [h.1, h.2.2.1, fresh_movesAll children before h.2.2.2, hostsOf]
theorem fresh_movesAll : ∀ (fs : List Fiber) (before : Option Nat), AreFresh fs → movesAll before fs = []
  | [], _, _ => rfl
  | f :: fs, before, h => by
    unfold AreFresh at h; unfold movesAll
    rw [f.fresh_moves _ h.1, fresh_movesAll fs before h.2]; rfl
end

mutual
theorem Fiber.fresh_level : ∀ f : Fiber, f.IsFresh → f.level = f.hosts
  | .text .., _ | .element .., _ => by unfold Fiber.level Fiber.hosts; rfl
  | .fragment _ _ gone children, h => by
    unfold Fiber.IsFresh at h; unfold Fiber.level Fiber.hosts
    rw [h.2.2.1, fresh_levelOf children h.2.2.2]; rfl
theorem fresh_levelOf : ∀ fs : List Fiber, AreFresh fs → levelOf fs = hostsOf fs
  | [], _ => by unfold levelOf hostsOf; rfl
  | f :: fs, h => by
    unfold AreFresh at h; unfold levelOf hostsOf
    rw [f.fresh_level h.1, fresh_levelOf fs h.2]
end

mutual
theorem Fiber.hosts_level : ∀ f : Fiber, ∀ x ∈ f.hosts, x ∈ f.level
  | .text .., _, h | .element .., _, h => by unfold Fiber.hosts at h; unfold Fiber.level; exact h
  | .fragment _ _ gone children, x, h => by
    unfold Fiber.hosts at h; unfold Fiber.level
    exact List.mem_append_right _ (hostsOf_level children x h)
theorem hostsOf_level : ∀ fs : List Fiber, ∀ x ∈ hostsOf fs, x ∈ levelOf fs
  | [], _, h => by unfold hostsOf at h; cases h
  | f :: fs, x, h => by
    unfold hostsOf at h; unfold levelOf
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ (f.hosts_level x h)
    · exact List.mem_append_right _ (hostsOf_level fs x h)
end

mutual
theorem Fiber.stay_hosts : ∀ f : Fiber, ∀ x ∈ f.stay, x ∈ f.hosts
  | .text .., _, h | .element .., _, h => by unfold Fiber.stay at h; unfold Fiber.hosts; split at h <;> first | exact h | cases h
  | .fragment _ _ gone children, x, h => by
    unfold Fiber.stay at h; unfold Fiber.hosts
    split at h
    · cases h
    · exact stayOf_hosts children x h
theorem stayOf_hosts : ∀ fs : List Fiber, ∀ x ∈ stayOf fs, x ∈ hostsOf fs
  | [], _, h => by unfold stayOf at h; cases h
  | f :: fs, x, h => by
    unfold stayOf at h; unfold hostsOf
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ (f.stay_hosts x h)
    · exact List.mem_append_right _ (stayOf_hosts fs x h)
end

mutual
theorem Fiber.leave_level : ∀ f : Fiber, ∀ x ∈ f.leave, x ∈ f.level
  | .text .., _, h | .element .., _, h => by unfold Fiber.leave at h; unfold Fiber.level; split at h <;> first | exact h | cases h
  | .fragment _ _ gone children, x, h => by
    unfold Fiber.leave at h; unfold Fiber.level
    split at h
    · cases h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (leaveOf_level children x h)
      · split at h
        · exact List.mem_append_right _ (hostsOf_level children x (stayOf_hosts children x h))
        · cases h
theorem leaveOf_level : ∀ fs : List Fiber, ∀ x ∈ leaveOf fs, x ∈ levelOf fs
  | [], _, h => by unfold leaveOf at h; cases h
  | f :: fs, x, h => by
    unfold leaveOf at h; unfold levelOf
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ (f.leave_level x h)
    · exact List.mem_append_right _ (leaveOf_level fs x h)
end

/-! ## One move -/

theorem split_unique {r : Nat} {a b c d : List Nat} (h : a ++ r :: b = c ++ r :: d) (ha : r ∉ a) (hc : r ∉ c) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil => cases c with
    | nil => simpa using h
    | cons x c => simp at h; exact absurd (h.1 ▸ List.mem_cons_self) hc
  | cons x a ih => cases c with
    | nil => simp at h; exact absurd (h.1 ▸ List.mem_cons_self) ha
    | cons y c =>
      simp only [List.cons_append, List.cons.injEq] at h
      have := ih h.2 (fun m => ha (List.mem_cons_of_mem _ m)) (fun m => hc (List.mem_cons_of_mem _ m))
      exact ⟨by rw [h.1, this.1], this.2⟩

theorem split_at {b : Nat} : ∀ {cs : List Nat}, b ∈ cs → cs.takeWhile (· != b) ++ b :: (cs.dropWhile (· != b)).tail = cs ∧ cs.dropWhile (· != b) = b :: (cs.dropWhile (· != b)).tail ∧
    b ∉ cs.takeWhile (· != b)
  | [], h => nomatch h
  | c :: cs, h => by
    by_cases e : c = b
    · subst e; simp
    · have := split_at ((List.mem_cons.1 h).resolve_left fun h => e h.symm)
      have e' : (c != b) = true := by simpa using e
      rw [List.takeWhile_cons, List.dropWhile_cons, e']
      simp only [ite_true]
      refine ⟨congrArg (c :: ·) this.1, this.2.1, fun h => ?_⟩
      rcases List.mem_cons.1 h with h | h
      · exact e h.symm
      · exact this.2.2 h

/-- What is so after a node was put at a place. -/
structure Put (n : Nat) (before : Option Nat) (cs cs' : List Nat) : Prop where
  nodup : cs'.Nodup
  mem : ∀ x, x ∈ cs' ↔ x = n ∨ x ∈ cs
  /-- The others are in the same order. -/
  others : ∀ q : Nat → Bool, q n = false → cs'.filter q = cs.filter q
  /-- It's the one before the others that stand behind it. -/
  there : ∀ (q : Nat → Bool) (D R : List Nat), q n = true → cs.filter (fun x => q x && x != n) = D ++ R → R.head? = before → cs'.filter q = D ++ n :: R

theorem put_right {n : Nat} {before : Option Nat} {cs : List Nat} (nodup : cs.Nodup) (hb : ∀ b, before = some b → b ∈ cs ∧ b ≠ n) :
    ∃ cs', (Move.put n before).on cs = some cs' ∧ Put n before cs cs' := by
  have ne := nodup.erase n
  have hne : n ∉ cs.erase n := nodup.not_mem_erase
  have hm (x : Nat) : x ∈ cs.erase n ↔ x ≠ n ∧ x ∈ cs := nodup.mem_erase_iff
  have same (q : Nat → Bool) : (cs.erase n).filter q = cs.filter (fun x => q x && x != n) := by
    rw [nodup.erase_eq_filter, List.filter_filter]
  have gone (q : Nat → Bool) (h : q n = false) : (cs.erase n).filter q = cs.filter q := by
    rw [same]; refine List.filter_congr fun x _ => ?_
    by_cases e : x = n
    · subst e; simp [h]
    · simp [e]
  cases before with
  | none =>
    refine ⟨_, rfl, ?_, fun x => ?_, fun q h => ?_, fun q D R h e hr => ?_⟩
    · rw [List.nodup_append]
      exact ⟨ne, by simp, fun a ha b hb => by rcases List.mem_singleton.1 hb with rfl; exact fun e => hne (e ▸ ha)⟩
    · simp only [List.mem_append, hm, List.mem_singleton]
      by_cases e : x = n <;> simp [e]
    · rw [List.filter_append, gone q h]; simp [h]
    · have : R = [] := by cases R with | nil => rfl | cons => cases hr
      subst this
      rw [List.filter_append, same, e]; simp [h]
  | some b =>
    obtain ⟨hb, bn⟩ := hb b rfl
    have hb' : b ∈ cs.erase n := (hm b).2 ⟨bn, hb⟩
    obtain ⟨whole, tail, nb⟩ := split_at hb'
    refine ⟨_, by simp only [Move.on, insertAt, hb', ite_true]; rfl, ?_⟩
    generalize (cs.erase n).takeWhile (· != b) = l at whole nb
    generalize (cs.erase n).dropWhile (· != b) = r at whole tail
    obtain ⟨r, rfl⟩ : ∃ r', r = b :: r' := ⟨_, tail⟩
    simp only [List.tail_cons] at whole
    rw [← whole] at hne ne
    have nl : n ∉ l := fun h => hne (List.mem_append_left _ h)
    have nr : n ∉ b :: r := fun h => hne (List.mem_append_right _ h)
    refine ⟨?_, fun x => ?_, fun q h => ?_, fun q D R h e hr => ?_⟩
    · rw [List.nodup_append] at ne ⊢
      refine ⟨ne.1, List.nodup_cons.2 ⟨nr, ne.2.1⟩, fun a ha c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact fun e => nl (e ▸ ha)
      · exact ne.2.2 a ha c hc
    · have := hm x
      rw [← whole] at this
      by_cases e : x = n
      · subst e; simp
      · simp only [e, ne_eq, not_false_eq_true, true_and, false_or, List.mem_append, List.mem_cons] at this ⊢
        exact this
    · rw [← gone q h, ← whole, List.filter_append, List.filter_append, List.filter_cons_of_neg (by simp [h])]
    · cases R with
      | nil => cases hr
      | cons r' R =>
        cases hr
        have qb : q b = true := by
          have : b ∈ cs.filter (fun x => q x && x != n) := by rw [e]; simp
          exact (Bool.and_eq_true_iff.1 (List.mem_filter.1 this).2).1
        have nd : (D ++ b :: R).Nodup := e ▸ nodup.sublist (List.filter_sublist)
        rw [← same, ← whole, List.filter_append, List.filter_cons_of_pos qb] at e
        obtain ⟨rfl, rfl⟩ := split_unique e (fun m => nb (List.mem_filter.1 m).1) (fun m => (List.nodup_append.1 nd).2.2 b m b List.mem_cons_self rfl)
        rw [List.filter_append, List.filter_cons_of_pos h, List.filter_cons_of_pos qb]

/-! ## Nodes that go, and nodes of a fiber that is put at its place -/

/-- Any nodes among the children can be taken away. -/
theorem drops_right : ∀ {ns cs : List Nat}, cs.Nodup → ns.Nodup → (∀ n ∈ ns, n ∈ cs) → runMoves (ns.map .drop) cs = some (cs.filter fun x => !ns.contains x)
  | [], cs, _, _, _ => by
    have : cs.filter (fun x => !([] : List Nat).contains x) = cs := List.filter_eq_self.2 fun _ _ => rfl
    rw [this]; rfl
  | n :: ns, cs, hc, hn, h => by
    have hm := h n List.mem_cons_self
    obtain ⟨nn, hn⟩ := List.nodup_cons.1 hn
    show (if n ∈ cs then some (cs.erase n) else none).bind (runMoves (ns.map .drop)) = _
    rw [ite_eq_left hm]
    show runMoves (ns.map .drop) (cs.erase n) = _
    rw [drops_right (hc.erase n) hn fun m hm => (hc.mem_erase_iff).2 ⟨fun e => nn (e ▸ hm), h m (List.mem_cons_of_mem _ hm)⟩, hc.erase_eq_filter, List.filter_filter]
    congr 1
    refine List.filter_congr fun x _ => ?_
    by_cases e : x = n <;> simp [e]

/-- What is so after some nodes were put at a place, one after the other. -/
structure Puts (ns : List Nat) (before : Option Nat) (cs cs' : List Nat) : Prop where
  nodup : cs'.Nodup
  mem : ∀ x, x ∈ cs' ↔ x ∈ ns ∨ x ∈ cs
  others : ∀ q : Nat → Bool, (∀ n ∈ ns, q n = false) → cs'.filter q = cs.filter q
  there : ∀ (q : Nat → Bool) (D R : List Nat), (∀ n ∈ ns, q n = true) → cs.filter (fun x => q x && !ns.contains x) = D ++ R → R.head? = before → cs'.filter q = D ++ ns ++ R

theorem puts_right {before : Option Nat} : ∀ {ns cs : List Nat}, cs.Nodup → ns.Nodup → (∀ b, before = some b → b ∈ cs ∧ b ∉ ns) →
    ∃ cs', runMoves (ns.map (.put · before)) cs = some cs' ∧ Puts ns before cs cs'
  | [], cs, hc, _, _ => ⟨cs, rfl, hc, by simp, fun _ _ => rfl, fun q D R _ e _ => by simpa using e⟩
  | n :: ns, cs, hc, hn, hb => by
    obtain ⟨nn, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨c₁, e₁, p₁⟩ := put_right (n := n) hc fun b h => ⟨(hb b h).1, fun e => (hb b h).2 (e ▸ List.mem_cons_self)⟩
    obtain ⟨c₂, e₂, p₂⟩ := puts_right (before := before) p₁.nodup hn fun b h => ⟨(p₁.mem b).2 (.inr (hb b h).1), fun m => (hb b h).2 (List.mem_cons_of_mem _ m)⟩
    refine ⟨c₂, ?_, p₂.nodup, fun x => ?_, fun q h => ?_, fun q D R h e hr => ?_⟩
    · show ((Move.put n before).on cs).bind _ = _
      rw [e₁]; exact e₂
    · rw [p₂.mem, p₁.mem, List.mem_cons]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro ((h | h) | h) <;> simp [h]
    · rw [p₂.others q fun m hm => h m (List.mem_cons_of_mem _ hm), p₁.others q (h n List.mem_cons_self)]
    · have := p₁.there (fun x => q x && !ns.contains x) D R (by simp [h n List.mem_cons_self, nn]) (by
        rw [← e]; refine List.filter_congr fun x _ => ?_
        by_cases e : x = n <;> simp [e]) hr
      have := p₂.there q (D ++ [n]) R (fun m hm => h m (List.mem_cons_of_mem _ hm)) (by rw [this]; simp) hr
      rw [this]; simp

/-! ## All moves of some fibers -/

/-- Of two lists one is among some nodes, and the other one isn't. -/
theorem filter_left {ns as bs : List Nat} (ha : ∀ x ∈ as, x ∈ ns) (hb : ∀ x ∈ bs, x ∉ ns) : (as ++ bs).filter (ns.contains ·) = as := by
  rw [List.filter_append, List.filter_eq_self.2 fun x hx => by simpa using ha x hx, List.filter_eq_nil_iff.2 fun x hx => by simpa using hb x hx, List.append_nil]

theorem filter_right {ns as bs : List Nat} (ha : ∀ x ∈ as, x ∉ ns) (hb : ∀ x ∈ bs, x ∈ ns) : (as ++ bs).filter (ns.contains ·) = bs := by
  rw [List.filter_append, List.filter_eq_nil_iff.2 fun x hx => by simpa using ha x hx, List.filter_eq_self.2 fun x hx => by simpa using hb x hx, List.nil_append]

mutual
theorem Fiber.hosts_sublist : ∀ f : Fiber, f.hosts.Sublist f.level
  | .text .. | .element .. => by unfold Fiber.hosts Fiber.level; exact .refl _
  | .fragment _ _ gone children => by unfold Fiber.hosts Fiber.level; exact (hostsOf_sublist children).trans (List.sublist_append_right _ _)
theorem hostsOf_sublist : ∀ fs : List Fiber, (hostsOf fs).Sublist (levelOf fs)
  | [] => by unfold hostsOf levelOf; exact .refl _
  | f :: fs => by unfold hostsOf levelOf; exact f.hosts_sublist.append (hostsOf_sublist fs)
end

/-- What is so before the moves of a fiber, or of some. The nodes that they are about and that are on the page already stay, or move, or go. And the next node behind them is there. -/
structure Before (stay leave level cs : List Nat) (before : Option Nat) : Prop where
  nodup : cs.Nodup
  levels : level.Nodup
  split : (cs.filter (level.contains ·)).Perm (stay ++ leave)
  next : ∀ b, before = some b → b ∈ cs ∧ b ∉ level

/-- What is so afterwards. -/
structure After (hosts stay leave level cs cs' : List Nat) (before : Option Nat) : Prop where
  nodup : cs'.Nodup
  mem : ∀ x, x ∈ cs' ↔ x ∈ hosts ∨ (x ∈ cs ∧ x ∉ level)
  /-- The others are in the same order. -/
  others : ∀ q : Nat → Bool, (∀ x ∈ level, q x = false) → cs'.filter q = cs.filter q
  /-- Where the nodes that stay were in order, and the next one behind them, all nodes of the fibers stand there in order now. -/
  there : ∀ (q : Nat → Bool) (A R : List Nat), (∀ x ∈ hosts, q x = true) → cs.filter (fun x => q x && !leave.contains x) = A ++ stay ++ R → R.head? = before →
    cs'.filter q = A ++ hosts ++ R

theorem Before.mem {stay leave level cs : List Nat} {before : Option Nat} (h : Before stay leave level cs before) (x : Nat) : x ∈ cs ∧ x ∈ level ↔ x ∈ stay ∨ x ∈ leave := by
  have := h.split.mem_iff (a := x)
  simpa [List.mem_filter] using this

theorem Before.apart {stay leave level cs : List Nat} {before : Option Nat} (h : Before stay leave level cs before) : (stay ++ leave).Nodup :=
  h.split.nodup (h.nodup.sublist List.filter_sublist)

/-- All nodes of a fiber are put before the next one. What the moves before that have done is in `cs₁`. -/
theorem put_after {hosts leave level cs cs₁ : List Nat} {before : Option Nat} (h : Before [] leave level cs before) (sub : hosts.Sublist level) (nodup : cs₁.Nodup)
    (mem : ∀ x, x ∉ level → (x ∈ cs₁ ↔ x ∈ cs)) (inside : ∀ x ∈ cs₁, x ∈ level → x ∈ hosts) (others : ∀ q : Nat → Bool, (∀ x ∈ level, q x = false) → cs₁.filter q = cs.filter q) :
    ∃ cs', runMoves (hosts.map (.put · before)) cs₁ = some cs' ∧ After hosts [] leave level cs cs' before := by
  have up : ∀ x ∈ hosts, x ∈ level := fun x hx => sub.subset hx
  obtain ⟨cs', e, p⟩ := puts_right (before := before) nodup (h.levels.sublist sub) fun b hb => ⟨(mem b (h.next b hb).2).2 (h.next b hb).1, fun m => (h.next b hb).2 (up b m)⟩
  refine ⟨cs', e, p.nodup, fun x => ?_, fun q hq => ?_, fun q A R hq e hr => ?_⟩
  · rw [p.mem]
    by_cases hx : x ∈ level
    · simp only [hx, not_true, and_false, or_false]
      exact ⟨fun m => m.elim id (inside x · hx), .inl⟩
    · simp only [hx, not_false_eq_true, and_true, mem x hx]
  · rw [p.others q fun n hn => hq n (up n hn), others q hq]
  · refine (p.there q A R hq ?_ hr)
    rw [List.append_nil] at e
    rw [← e]
    have one : cs₁.filter (fun x => q x && !hosts.contains x) = cs₁.filter (fun x => q x && !level.contains x) := by
      refine List.filter_congr fun x hx => ?_
      by_cases m : x ∈ level
      · simp [m, inside x hx m]
      · have : x ∉ hosts := fun n => m (up x n)
        simp [m, this]
    rw [one, others _ fun x hx => by simp [hx]]
    refine List.filter_congr fun x hx => ?_
    have := h.mem x
    by_cases m : x ∈ level
    · have : x ∈ leave := by simpa [hx, m] using this
      simp [m, this]
    · have : x ∉ leave := by simpa [m] using this
      simp [m, this]

mutual
theorem Fiber.moves_right : ∀ (f : Fiber) (before : Option Nat) (cs : List Nat), f.IsTracked → Before f.stay f.leave f.level cs before →
    ∃ cs', runMoves (f.moves before) cs = some cs' ∧ After f.hosts f.stay f.leave f.level cs cs' before
  | .text p n _ old, before, cs, _, h => by
    unfold Fiber.stay Fiber.leave Fiber.level at h
    unfold Fiber.moves Fiber.stay Fiber.leave Fiber.level Fiber.hosts
    exact one_right p.isPlaced old.isSome n before cs h
  | .element p n _ _ old _ _, before, cs, _, h => by
    unfold Fiber.stay Fiber.leave Fiber.level at h
    unfold Fiber.moves Fiber.stay Fiber.leave Fiber.level Fiber.hosts
    exact one_right p.isPlaced old.isSome n before cs h
  | .fragment p isNew gone children, before, cs, t, h => by
    unfold Fiber.IsTracked at t
    unfold Fiber.stay Fiber.leave Fiber.level at h
    unfold Fiber.moves Fiber.stay Fiber.leave Fiber.level Fiber.hosts
    cases isNew with
    | true =>
      simp only [ite_true] at t h ⊢
      obtain ⟨placed, rfl, fresh⟩ := t
      simp only [placed, ite_true] at h ⊢
      have none_ : hostsOf [] = [] := by unfold hostsOf; rfl
      rw [none_, fresh_levelOf children fresh, List.nil_append] at h ⊢
      rw [fresh_movesAll children before fresh]
      exact put_after h (.refl _) h.nodup (fun _ _ => Iff.rfl) (fun _ _ m => m) fun _ _ => rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false] at t h ⊢
      -- first go those that are gone
      have ups := h.levels
      obtain ⟨ng, nc, apart⟩ := List.nodup_append.1 ups
      have gone_mem : ∀ x ∈ hostsOf gone, x ∈ cs := fun x hx => ((h.mem x).2 (.inr (by simp [hx]))).1
      have e₀ := drops_right h.nodup ng gone_mem
      generalize hcs₀ : cs.filter (fun x => !(hostsOf gone).contains x) = cs₀ at e₀
      have mem₀ (x : Nat) : x ∈ cs₀ ↔ x ∈ cs ∧ x ∉ hostsOf gone := by rw [← hcs₀]; simp [List.mem_filter]
      have filter₀ (q : Nat → Bool) : cs₀.filter q = cs.filter fun x => q x && !(hostsOf gone).contains x := by rw [← hcs₀, List.filter_filter]
      -- then the children move
      have whole : (cs.filter ((hostsOf gone ++ levelOf children).contains ·)).Perm (stayOf children ++ hostsOf gone ++ leaveOf children) := by
        refine h.split.trans ?_
        split
        · simp only [List.nil_append]
          exact List.perm_append_comm.trans (.of_eq (List.append_assoc _ _ _).symm)
        · simp only [List.append_nil]; exact .of_eq (List.append_assoc _ _ _).symm
      have h₀ : Before (stayOf children) (leaveOf children) (levelOf children) cs₀ before := by
        refine ⟨by rw [← hcs₀]; exact h.nodup.sublist List.filter_sublist, nc, ?_, fun b hb => ?_⟩
        · have part := whole.filter ((levelOf children).contains ·)
          rw [List.filter_filter] at part
          have left : cs₀.filter ((levelOf children).contains ·) = cs.filter fun x => (levelOf children).contains x && (hostsOf gone ++ levelOf children).contains x := by
            rw [filter₀]
            refine List.filter_congr fun x _ => ?_
            by_cases m : x ∈ levelOf children
            · have : x ∉ hostsOf gone := fun g => apart x g x m rfl
              simp [m, this]
            · simp [m]
          rw [left]
          refine part.trans (.of_eq ?_)
          rw [List.append_assoc, List.filter_append, filter_right (fun x hx m => apart x hx x m rfl) (leaveOf_level children),
            List.filter_eq_self.2 fun x hx => by simpa using hostsOf_level children x (stayOf_hosts children x hx)]
        · have := h.next b hb
          simp only [List.mem_append, not_or] at this
          exact ⟨(mem₀ b).2 ⟨this.1, this.2.1⟩, this.2.2⟩
      obtain ⟨cs₁, e₁, a₁⟩ := movesAll_right children before cs₀ t h₀
      rw [runMoves_append, runMoves_append, e₀]
      simp only [Option.bind_some, e₁]
      have others₁ (q : Nat → Bool) (hq : ∀ x ∈ hostsOf gone ++ levelOf children, q x = false) : cs₁.filter q = cs.filter q := by
        rw [a₁.others q fun x hx => hq x (List.mem_append_right _ hx), filter₀]
        refine List.filter_congr fun x _ => ?_
        by_cases m : x ∈ hostsOf gone
        · simp [m, hq x (List.mem_append_left _ m)]
        · simp [m]
      have up : ∀ x ∈ hostsOf children, x ∈ levelOf children := fun x hx => (hostsOf_sublist children).subset hx
      cases placed : p.isPlaced with
      | true =>
        simp only [placed, ite_true] at h ⊢
        refine put_after h ((hostsOf_sublist children).trans (List.sublist_append_right _ _)) a₁.nodup (fun x hx => ?_) (fun x hx m => ?_) others₁
        · simp only [List.mem_append, not_or] at hx
          have : x ∉ hostsOf children := fun m => hx.2 (up x m)
          rw [a₁.mem, mem₀]; simp [hx.1, hx.2, this]
        · rcases (a₁.mem x).1 hx with m | ⟨m, n⟩
          · exact m
          · exact absurd ((List.mem_append.1 ‹_›).resolve_right n) ((mem₀ x).1 m).2
      | false =>
        simp only [Bool.false_eq_true, ite_false, List.append_nil]
        refine ⟨cs₁, rfl, a₁.nodup, fun x => ?_, others₁, fun q A R hq e hr => a₁.there q A R hq ?_ hr⟩
        · rw [a₁.mem, mem₀]; simp [and_assoc]
        · rw [filter₀, ← e]
          refine List.filter_congr fun x _ => ?_
          cases q x <;> simp [Bool.and_comm]
theorem movesAll_right : ∀ (fs : List Fiber) (before : Option Nat) (cs : List Nat), AreTracked fs → Before (stayOf fs) (leaveOf fs) (levelOf fs) cs before →
    ∃ cs', runMoves (movesAll before fs) cs = some cs' ∧ After (hostsOf fs) (stayOf fs) (leaveOf fs) (levelOf fs) cs cs' before
  | [], before, cs, _, h => by
    unfold movesAll hostsOf stayOf leaveOf levelOf
    refine ⟨cs, rfl, h.nodup, by simp, fun _ _ => rfl, fun q A R _ e _ => by simpa using e⟩
  | f :: fs, before, cs, t, h => by
    unfold AreTracked at t
    unfold stayOf leaveOf levelOf at h
    unfold movesAll hostsOf stayOf leaveOf levelOf
    obtain ⟨nf, ns, apart⟩ := List.nodup_append.1 h.levels
    -- the first fiber
    have h₁ : Before f.stay f.leave f.level cs ((stableOf fs).or before) := by
      refine ⟨h.nodup, nf, ?_, fun b hb => ?_⟩
      · have part := h.split.filter (f.level.contains ·)
        rw [List.filter_filter] at part
        have left : cs.filter (f.level.contains ·) = cs.filter fun x => f.level.contains x && (f.level ++ levelOf fs).contains x :=
          List.filter_congr fun x _ => by by_cases m : x ∈ f.level <;> simp [m]
        rw [left]
        refine part.trans (.of_eq ?_)
        rw [List.filter_append, filter_left (fun x hx => f.hosts_level x (f.stay_hosts x hx)) fun x hx m => apart x m x (hostsOf_level fs x (stayOf_hosts fs x hx)) rfl,
          filter_left (f.leave_level) fun x hx m => apart x m x (leaveOf_level fs x hx) rfl]
      · cases hs : stableOf fs with
        | none =>
          rw [hs] at hb
          have := h.next b hb
          simp only [List.mem_append, not_or] at this
          exact ⟨this.1, this.2.1⟩
        | some b' =>
          rw [hs] at hb
          cases hb
          rw [stableOf_head] at hs
          have m := List.mem_of_head? hs
          exact ⟨((h.mem b).2 (.inl (by simp [m]))).1, fun n => apart b n b (hostsOf_level fs b (stayOf_hosts fs b m)) rfl⟩
    obtain ⟨cs₁, e₁, a₁⟩ := f.moves_right _ cs t.1 h₁
    have keep (q : Nat → Bool) (hq : ∀ x, q x = true → x ∈ levelOf fs) : cs₁.filter q = cs.filter q := a₁.others q fun x hx => by
      cases e : q x with
      | false => rfl
      | true => exact absurd rfl (apart x hx x (hq x e))
    have keep_mem {x : Nat} (hx : x ∉ f.level) : x ∈ cs₁ ↔ x ∈ cs := by
      have : x ∉ f.hosts := fun m => hx (f.hosts_level x m)
      rw [a₁.mem]; simp [hx, this]
    -- and the others
    have h₂ : Before (stayOf fs) (leaveOf fs) (levelOf fs) cs₁ before := by
      refine ⟨a₁.nodup, ns, ?_, fun b hb => ?_⟩
      · rw [keep _ fun x hx => by simpa using hx]
        have part := h.split.filter ((levelOf fs).contains ·)
        rw [List.filter_filter] at part
        have left : cs.filter ((levelOf fs).contains ·) = cs.filter fun x => (levelOf fs).contains x && (f.level ++ levelOf fs).contains x :=
          List.filter_congr fun x _ => by by_cases m : x ∈ levelOf fs <;> simp [m]
        rw [left]
        refine part.trans (.of_eq ?_)
        rw [List.filter_append, filter_right (fun x hx m => apart x (f.hosts_level x (f.stay_hosts x hx)) x m rfl) fun x hx => hostsOf_level fs x (stayOf_hosts fs x hx),
          filter_right (fun x hx m => apart x (f.leave_level x hx) x m rfl) (leaveOf_level fs)]
      · have := h.next b hb
        simp only [List.mem_append, not_or] at this
        exact ⟨(keep_mem this.2.1).2 this.1, this.2.2⟩
    obtain ⟨cs₂, e₂, a₂⟩ := movesAll_right fs before cs₁ t.2 h₂
    refine ⟨cs₂, by rw [runMoves_append, e₁]; exact e₂, a₂.nodup, fun x => ?_, fun q hq => ?_, fun q A R hq e hr => ?_⟩
    · rw [a₂.mem, a₁.mem]
      have : x ∈ f.hosts → x ∉ levelOf fs := fun m n => apart x (f.hosts_level x m) x n rfl
      simp only [List.mem_append, not_or]
      constructor
      · rintro (m | ⟨m | m, n⟩)
        · exact .inl (.inr m)
        · exact .inl (.inl m)
        · exact .inr ⟨m.1, m.2, n⟩
      · rintro ((m | m) | m)
        · exact .inr ⟨.inl m, this m⟩
        · exact .inl m
        · exact .inr ⟨.inr ⟨m.1, m.2.1⟩, m.2.2⟩
    · rw [a₂.others q fun x hx => hq x (List.mem_append_right _ hx), a₁.others q fun x hx => hq x (List.mem_append_left _ hx)]
    · have one := a₁.there (fun x => q x && !(leaveOf fs).contains x) A (stayOf fs ++ R) (fun x hx => by
          have : x ∉ leaveOf fs := fun m => apart x (f.hosts_level x hx) x (leaveOf_level fs x m) rfl
          simp [hq x (List.mem_append_left _ hx), this]) (by
          rw [← List.append_assoc, List.append_assoc A, ← e]
          refine List.filter_congr fun x _ => ?_
          cases q x <;> simp [Bool.and_comm]) (by rw [List.head?_append, hr, stableOf_head])
      have two := a₂.there q (A ++ f.hosts) R (fun x hx => hq x (List.mem_append_right _ hx)) (by rw [one]; simp) hr
      rw [two]; simp
/-- A fiber with one node. -/
theorem one_right (isPlaced isOld : Bool) (n : Nat) (before : Option Nat) (cs : List Nat)
    (h : Before (if isPlaced then [] else [n]) (if isPlaced && isOld then [n] else []) [n] cs before) :
    ∃ cs', runMoves (if isPlaced then [.put n before] else []) cs = some cs' ∧ After [n] (if isPlaced then [] else [n]) (if isPlaced && isOld then [n] else []) [n] cs cs' before := by
  cases isPlaced with
  | true =>
    simp only [ite_true, Bool.true_and] at h ⊢
    exact put_after h (.refl _) h.nodup (fun _ _ => Iff.rfl) (fun _ _ m => m) fun _ _ => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.false_and] at h ⊢
    have here : n ∈ cs := ((h.mem n).2 (by simp)).1
    refine ⟨cs, rfl, h.nodup, fun x => ?_, fun _ _ => rfl, fun q A R _ e _ => by simpa using e⟩
    by_cases e : x = n
    · subst e; simp [here]
    · simp [e]
end

/-- The children of a node end in the order of its fibers, whatever they were before: when those that stay are in order, and each of the others is moved or taken away. -/
theorem order_right {fs : List Fiber} {cs : List Nat} (tracked : AreTracked fs) (h : Before (stayOf fs) (leaveOf fs) (levelOf fs) cs none) (order : cs.filter ((stayOf fs).contains ·) = stayOf fs)
    (all : ∀ x ∈ cs, x ∈ levelOf fs) : runMoves (movesAll none fs) cs = some (hostsOf fs) := by
  obtain ⟨cs', e, a⟩ := movesAll_right fs none cs tracked h
  have := a.there (fun _ => true) [] [] (fun _ _ => rfl) (by
    rw [List.nil_append, List.append_nil]
    refine (List.filter_congr fun x hx => ?_).trans order
    have m := (h.mem x).1 ⟨hx, all x hx⟩
    have n := h.apart
    by_cases s : x ∈ stayOf fs
    · have : x ∉ leaveOf fs := fun l => (List.nodup_append.1 n).2.2 x s x l rfl
      simp [s, this]
    · simp [s, m.resolve_left s]) rfl
  rw [List.filter_eq_self.2 fun _ _ => rfl] at this
  rw [e, this, List.nil_append, List.append_nil]

end ReactDom.Page
