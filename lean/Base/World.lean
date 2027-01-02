import Base.Run

/-!
# A part of the world

What a proof says of the memory is about a part of it: some places, and what is in them. `A ∗ B` says that there are two parts with no place in both, one for `A` and one for `B`. The places are those of
lean-web's own world: the store, the execution contexts, the host with its queues, and the choices that come from outside. There is no second memory here.
-/

namespace Base

open Ecma Ecma.Machine

variable {M : Ecma.Model} {H : HostOps M}

/-- One place that a program can change. The host with its queues and the execution contexts are places, too. -/
inductive Place (M : Ecma.Model) (H : HostOps M) where
  | kind (r : Ref) | field (r : Ref) (f : Name) | elems (r : Ref) | prop (r : Ref) (k : Key M.toSorts) | keys (r : Ref) | binding (r : Ref) (x : M.Str) | suspended (r : Ref)
  | contexts | host | choices
/-- What is in a place. A property that an object doesn't have is `none`, and that is known then, too. -/
abbrev Place.Holds : Place M H → Type
  | .kind _ => Option Name
  | .field .. => Value M
  | .elems _ => List (Value M)
  | .prop .. => Option (Property M.toSorts)
  | .keys _ => List (Key M.toSorts)
  | .binding .. => Option (Binding M.toSorts)
  | .suspended _ => List (Frame M.toSorts)
  | .contexts => List Ref
  | .host => H.State
  | .choices => List H.Choice
def World.at (w : World M H) : (p : Place M H) → p.Holds
  | .kind r => M.kind w.store r | .field r f => M.field w.store r f | .elems r => M.elems w.store r | .prop r k => M.prop w.store r k | .keys r => M.propKeys w.store r
  | .binding r x => M.binding w.store r x | .suspended r => M.suspended w.store r | .contexts => w.context | .host => w.host | .choices => w.choices
/-- Something is there. Only such places can be in a part: an address where nothing is can be taken by the next new object. -/
def Place.There (w : World M H) : Place M H → Prop
  | .kind r | .field r _ | .elems r | .prop r _ | .keys r | .binding r _ | .suspended r => M.kind w.store r ≠ none
  | .contexts | .host | .choices => True

/-- A part of the world: what is in some places. -/
abbrev Part (M : Ecma.Model) (H : HostOps M) := (p : Place M H) → Option p.Holds
def Part.and (a b : Part M H) : Part M H := fun p => (a p).or (b p)
def Apart (a b : Part M H) : Prop := ∀ p, a p = none ∨ b p = none
def In (w : World M H) (a : Part M H) : Prop := ∀ p c, a p = some c → p.There w ∧ World.at w p = c
/-- Something said of a part of the world. -/
abbrev Says (M : Ecma.Model) (H : HostOps M) := Part M H → Prop
def both (A B : Says M H) : Says M H := fun h => ∃ a b, Apart a b ∧ h = a.and b ∧ A a ∧ B b
infixr:35 " ∗ " => both

theorem assoc (a b c : Part M H) : (a.and b).and c = a.and (b.and c) := by funext p; simp [Part.and, Option.or_assoc]
theorem Apart.symm {a b : Part M H} (h : Apart a b) : Apart b a := fun p => (h p).symm
theorem apart_and {a b c : Part M H} : Apart (a.and b) c ↔ Apart a c ∧ Apart b c := by
  constructor
  · intro h; refine ⟨fun p => ?_, fun p => ?_⟩ <;> rcases h p with h | h <;> simp_all [Part.and]
  · intro ⟨h, g⟩ p; rcases h p with h | h <;> rcases g p with g | g <;> simp_all [Part.and]
theorem and_apart {a b c : Part M H} : Apart a (b.and c) ↔ Apart a b ∧ Apart a c :=
  ⟨fun h => let ⟨x, y⟩ := apart_and.1 h.symm; ⟨x.symm, y.symm⟩, fun ⟨x, y⟩ => (apart_and.2 ⟨x.symm, y.symm⟩).symm⟩

end Base
