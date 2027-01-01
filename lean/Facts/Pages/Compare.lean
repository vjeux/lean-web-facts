import Facts.Pages.Certify

/-!
# Comparing two scripts on a page that waits for its visitor

`Pages.Loaded.compare` looks for a certificate that `Watch.verify` says yes to. Its theorem is about everything that the visitor can do, however often (spec 010 FR7, spec 030 FR13).
-/

namespace Facts

/-- How many steps of the standard a run may take. No proof looks at the number. -/
@[irreducible] def budget : Nat := 100000000

/-- The same for a script of some length, and for others that are compared with it: a longer one has more to do. -/
@[irreducible] def budgetFor (src : Source) : Nat := budget + 10000 * src.length

/-- A page that waits for its visitor, in the engine of each browser, and how its states are copied. -/
structure Pages where
  watch : (p : EcmaEngine.Profile) → p ∈ Page.browsers → Watch p
  copies : ∀ p hp, Certify.Copies (watch p hp)
  /-- How many states a page can have at most when the search lists them. -/
  mostStates : Nat := 64

namespace Pages

/-- Two scripts can stand for each other on a page: in the engine of each browser they show the same in the same order, whatever the visitor does and however often, and no run of
either ends because the model gives up. -/
def Same (W : Pages) (src out : Source) : Prop :=
  ∀ p hp, (W.watch p hp).page.Interchangeable ((W.watch p hp).page.start src) ((W.watch p hp).page.start out)

/-- A page with a script in one engine, and where it waits for the first time. What the search goes by has the cells that were there before the script. -/
structure Loaded where
  p : EcmaEngine.Profile
  watch : Watch p
  /-- How many steps a run may take, also one of another script that is compared. -/
  budget : Nat
  mostStates : Nat
  setting : Option (Certify.Setting watch)
  waiting : Option watch.Conf

/-- A script on a page that is there already. -/
def loadOn {p : EcmaEngine.Profile} (w : Watch p) (C : Certify.Copies w) (mostStates : Nat) (src : Source) : Loaded :=
  let c := w.page.start src
  ⟨p, w, budgetFor src, mostStates, Certify.settingOf C (budgetFor src) c, w.comesTo (budgetFor src) c⟩

def load (W : Pages) (src : Source) (p : EcmaEngine.Profile) (hp : p ∈ Page.browsers) : Loaded := loadOn (W.watch p hp) (W.copies p hp) W.mostStates src

/-- How to load any script in the engine of each browser. What belongs to the page alone is done once. -/
def ready (W : Pages) : List (Source → Loaded) := Page.browsers.attach.map fun p =>
  let w := W.watch p.1 p.2
  loadOn w (W.copies p.1 p.2) W.mostStates

/-- The same in the engine of each browser, side by side. -/
def loadAll (W : Pages) (src : Source) : List Loaded := (Page.browsers.attach.map fun p => Task.spawn fun _ => W.load src p.1 p.2).map Task.get

/-- Whether a certificate is found for another script, and fits. The answer is how many states the page has with both, or why there is none. What belongs to one state alone is done for
all of them at the same time, by the search and by the check. -/
def Loaded.compare (l : Loaded) (out : Source) : Except Certify.Failure Nat :=
  match l.setting, l.waiting, l.watch.comesTo l.budget (l.watch.page.start out) with
  | some S, some w, some v => match Certify.certify S l.mostStates w v with
    | .ok cert => match l.watch.verify S.inPage l.budget w v cert with
      | true => .ok cert.places.size
      | false => .error (.stopped "the certificate doesn't fit")
    | .error why => .error why
  | none, _, _ => .error (.stopped "some cell leads out of the page")
  | some _, none, _ => .error (.stopped "the page never waits with the first script")
  | some _, some _, none => .error (.stopped "the page never waits with the second script")

theorem compare_sound {W : Pages} {src out : Source} {p : EcmaEngine.Profile} {hp : p ∈ Page.browsers} {n : Nat} (h : (W.load src p hp).compare out = .ok n) :
    (W.watch p hp).page.Interchangeable ((W.watch p hp).page.start src) ((W.watch p hp).page.start out) := by
  unfold Loaded.compare at h
  split at h
  · next S w v _ hw hv =>
    split at h
    · split at h
      · next hc => exact Watch.verify_sound (Watch.comesTo_sound hw) (Watch.comesTo_sound hv) hc
      · cases h
    · cases h
  · cases h
  · cases h
  · cases h

/-- Whether that is so in each engine. -/
def agrees (loaded : List Loaded) (out : Source) : Bool := ((loaded.map fun l => Task.spawn fun _ => (l.compare out).isOk).map Task.get).all id

theorem agrees_sound {W : Pages} {src out : Source} (h : agrees (W.loadAll src) out = true) : W.Same src out := by
  intro p hp
  unfold agrees loadAll at h
  rw [List.map_map, List.map_map, List.map_map, List.all_map, List.all_eq_true] at h
  have here : ((W.load src p hp).compare out).isOk = true := h ⟨p, hp⟩ (List.mem_attach ..)
  cases hc : (W.load src p hp).compare out with
  | ok n => exact compare_sound hc
  | error => rw [hc] at here; cases here

end Pages

end Facts
