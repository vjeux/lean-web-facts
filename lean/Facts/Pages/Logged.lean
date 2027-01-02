import Facts.Filling
import Host.Test.State
import Facts.Pages.Behavior

/-!
# What a ledger has logged

lean-web keeps effects and errors in two lists, each entry with its step. `Logged l k es` says that these are the entries `es` in their order, all
logged by the step `k`. What a run shows follows from `es` alone (spec 010 FR3), so two runs that logged the same entries show the same, however many steps each of them took.
-/

namespace Facts

open Ecma Ecma.Machine

def Entry.isEffect : Entry → Bool
  | .effect .. => true
  | .error .. => false

/-- The effects of a ledger with their steps, the first one first. -/
def effectsOf (l : Host.Ledger) : List (Nat × Entry) := l.effects.reverse.map fun e => (e.step, .effect e.effect)

/-- The same of its errors. -/
def errorsOf (l : Host.Ledger) : List (Nat × Entry) := l.errors.reverse.map fun e => (e.step, .error e.kind e.name e.message)

/-- A ledger has logged these entries, in this order and by the step `k`. -/
structure Timed (l : Host.Ledger) (k : Nat) (ts : List (Nat × Entry)) : Prop where
  sorted : ts.Pairwise fun a b => a.1 < b.1
  before : ∀ t ∈ ts, t.1 ≤ k
  effects : effectsOf l = ts.filter fun t => t.2.isEffect
  errors : errorsOf l = ts.filter fun t => !t.2.isEffect

def Logged (l : Host.Ledger) (k : Nat) (es : List Entry) : Prop := ∃ ts, Timed l k ts ∧ ts.map (·.2) = es

/-- Two lists of entries as one, in the order of their steps when both are in order. `n` is how many entries there are at most. `List.merge` is the same, but the kernel can't compute it. -/
def merged : (n : Nat) → List (Nat × Entry) → List (Nat × Entry) → List (Nat × Entry)
  | 0, _, _ => []
  | _ + 1, [], bs => bs
  | _ + 1, as, [] => as
  | n + 1, a :: as, b :: bs => match Nat.ble a.1 b.1 with
    | true => a :: merged n as (b :: bs)
    | false => b :: merged n (a :: as) bs

/-- What a ledger has logged by a step, when its entries are in the order of their steps. -/
def logged? (l : Host.Ledger) (k : Nat) : Option (List Entry) :=
  let es := effectsOf l
  let us := errorsOf l
  let ts := merged (es.length + us.length + 1) es us
  if ts.Pairwise (fun a b => a.1 < b.1) ∧ (∀ t ∈ ts, t.1 ≤ k) ∧ effectsOf l = ts.filter (fun t => t.2.isEffect) ∧
      errorsOf l = ts.filter (fun t => !t.2.isEffect) then some (ts.map (·.2)) else none

theorem logged?_spec {l : Host.Ledger} {k : Nat} {es : List Entry} (h : logged? l k = some es) : Logged l k es := by
  unfold logged? at h
  simp only at h
  split at h
  · next hc => exact ⟨_, ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩, Option.some.inj h⟩
  · cases h

/-- What is shown by a ledger that has logged `es`, and by an environment whose text is `final`. -/
def view (es : List Entry) (final : String) : Shown := { log := es, final, exit := .completed }

/-- Two parts of a list that is in order, merged by that order. -/
theorem merge_filter (p : Nat × Entry → Bool) : ∀ ts : List (Nat × Entry), ts.Pairwise (fun a b => a.1 < b.1) →
    (ts.filter p).merge (ts.filter fun t => !p t) (fun a b => a.1 ≤ b.1) = ts
  | [], _ => by simp
  | t :: ts, h => by
    rw [List.pairwise_cons] at h
    have ih := merge_filter p ts h.2
    cases hp : p t with
    | true =>
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hp])]
      cases hb : ts.filter fun t => !p t with
      | nil => rw [hb] at ih; rw [List.merge_right] at ih ⊢; rw [ih]
      | cons b bs =>
        have hm : b ∈ ts := (List.mem_filter.1 (hb ▸ List.mem_cons_self : b ∈ ts.filter fun t => !p t)).1
        rw [List.cons_merge_cons, ite_eq_left (by simpa using Nat.le_of_lt (h.1 b hm)), ← hb, ih]
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp]), List.filter_cons_of_pos (by simp [hp])]
      cases ha : ts.filter p with
      | nil => rw [ha] at ih; rw [List.nil_merge] at ih ⊢; rw [ih]
      | cons a as =>
        have hm : a ∈ ts := (List.mem_filter.1 (ha ▸ List.mem_cons_self : a ∈ ts.filter p)).1
        rw [List.cons_merge_cons, ite_eq_right (by simpa using h.1 a hm), ← ha, ih]



theorem Timed.timeline {l : Host.Ledger} {k : Nat} {ts : List (Nat × Entry)} (h : Timed l k ts) (final : String) (exit : Host.Exit) :
    timeline (Host.Observation.ofLedger l final exit) = ts := by
  show (effectsOf l).merge (errorsOf l) _ = ts
  rw [h.effects, h.errors]
  exact merge_filter _ ts h.sorted

/-- spec 010 FR3: what a run shows follows from what it logged, and from the text of its environment. -/
theorem Logged.shown {l : Host.Ledger} {k : Nat} {es : List Entry} (h : Logged l k es) (final : String) :
    shown (Host.Observation.ofLedger l final .completed) = view es final := by
  obtain ⟨ts, ht, rfl⟩ := h
  unfold Facts.shown view
  rw [ht.timeline]
  rfl

/-- What was logged is in the ledger. -/
theorem Logged.unique {l : Host.Ledger} {k : Nat} {es : List Entry} (h : Logged l k es) :
    (timeline (Host.Observation.ofLedger l "" .completed)).map (·.2) = es := by
  obtain ⟨ts, ht, rfl⟩ := h
  rw [ht.timeline]

theorem Logged.later {l : Host.Ledger} {k k' : Nat} {es : List Entry} (h : Logged l k es) (hk : k ≤ k') : Logged l k' es := by
  obtain ⟨ts, ht, he⟩ := h
  exact ⟨ts, { ht with before := fun t hm => Nat.le_trans (ht.before t hm) hk }, he⟩

/-- What was logged is in the entries alone. -/
theorem Logged.of_entries {l l' : Host.Ledger} {k : Nat} {es : List Entry} (h : Logged l k es) (he : l'.effects = l.effects) (hr : l'.errors = l.errors) : Logged l' k es := by
  obtain ⟨ts, ht, rfl⟩ := h
  exact ⟨ts, { ht with effects := by rw [← ht.effects]; simp only [effectsOf, he], errors := by rw [← ht.errors]; simp only [errorsOf, hr] }, rfl⟩

theorem Logged.nothing {l : Host.Ledger} (he : l.effects = []) (hr : l.errors = []) (k : Nat) : Logged l k [] :=
  ⟨[], { sorted := .nil, before := fun _ h => (nomatch h), effects := by simp only [effectsOf, he]; rfl, errors := by simp only [errorsOf, hr]; rfl }, rfl⟩

/-- One more effect. -/
theorem Logged.log {l : Host.Ledger} {k : Nat} {es : List Entry} (h : Logged l k es) (e : Host.Effect) :
    Logged (l.log (k + 1) e) (k + 1) (es ++ [.effect e]) := by
  obtain ⟨ts, ht, rfl⟩ := h
  refine ⟨ts ++ [(k + 1, .effect e)], ⟨?_, ?_, ?_, ?_⟩, by rw [List.map_append]; rfl⟩
  · refine List.pairwise_append.2 ⟨ht.sorted, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.1 hb]
    exact Nat.lt_succ_of_le (ht.before a ha)
  · intro t hm
    rcases List.mem_append.1 hm with hm | hm
    · exact Nat.le_succ_of_le (ht.before t hm)
    · rw [List.mem_singleton.1 hm]; exact Nat.le_refl _
  · rw [List.filter_append, ← ht.effects]
    simp only [effectsOf, Host.Ledger.log, List.reverse_cons, List.map_append]; rfl
  · rw [List.filter_append, ← ht.errors]
    simp only [errorsOf, Host.Ledger.log]
    exact (List.append_nil _).symm

/-- One more error. -/
theorem Logged.report {l : Host.Ledger} {k : Nat} {es : List Entry} (h : Logged l k es) (kind : Host.ErrorKind) (name message : String) :
    Logged (l.report (k + 1) kind name message) (k + 1) (es ++ [.error kind name message]) := by
  obtain ⟨ts, ht, rfl⟩ := h
  refine ⟨ts ++ [(k + 1, .error kind name message)], ⟨?_, ?_, ?_, ?_⟩, by rw [List.map_append]; rfl⟩
  · refine List.pairwise_append.2 ⟨ht.sorted, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.1 hb]
    exact Nat.lt_succ_of_le (ht.before a ha)
  · intro t hm
    rcases List.mem_append.1 hm with hm | hm
    · exact Nat.le_succ_of_le (ht.before t hm)
    · rw [List.mem_singleton.1 hm]; exact Nat.le_refl _
  · rw [List.filter_append, ← ht.effects]
    simp only [effectsOf, Host.Ledger.report]
    exact (List.append_nil _).symm
  · rw [List.filter_append, ← ht.errors]
    simp only [errorsOf, Host.Ledger.report, List.reverse_cons, List.map_append]; rfl

/-! ## Where a text is not known -/

/-- An entry of the log in a run with unknowns. -/
inductive Said (S : Sorts) where
  | known (e : Entry)
  /-- A String that is printed. It may be an unknown. -/
  | printed (text : Val S)

instance {S : Sorts} [DecidableEq (Val S)] : DecidableEq (Said S)
  | .known e, .known e' => decidable_of_iff (e = e') (by simp)
  | .printed t, .printed t' => decidable_of_iff (t = t') (by simp)
  | .known .., .printed .. => isFalse (by simp)
  | .printed .., .known .. => isFalse (by simp)

section
variable {M : Model}

/-- The String that a value is, when the unknowns are these. Of a mark that hides something nothing is known. -/
def textUnder (u : Ref → Option (LanguageValue M.toSorts)) : Value M → M.Str
  | .str s => s
  | .sym r => match u r with
    | some ⟨.str s, _⟩ => s
    | _ => M.strLit u%""
  | _ => M.strLit u%""

theorem textUnder_val {F : Facts.Filling M.toSorts} {v : Value M} {s : M.Str} (hv : F.hides v = false) (h : F.val v = .str s) : textUnder F.unknown v = s := by
  cases v <;> first
    | (cases h; done)
    | (cases h; rfl)
    | (rcases F.real_cases hv with e | ⟨_, e⟩ <;> rw [e] at h <;> cases h; done)
    | (rename_i r
       cases hr : F.unknown r with
       | none => rw [F.val_sym hr] at h; cases h
       | some w =>
         rw [F.val_sym_unknown hr] at h
         obtain ⟨w, hw⟩ := w
         cases h
         simp only [textUnder, hr])

/-- A String that is printed is a line of the standard output. -/
def line (s : M.Str) : Host.Effect := .write .stdout (Host.Test.textOf s ++ "\n").toUTF8

/-- What an entry is, when the unknowns are these. -/
def Said.entry (u : Ref → Option (LanguageValue M.toSorts)) : Said M.toSorts → Entry
  | .known e => e
  | .printed v => .effect (line (textUnder u v))

end

end Facts
