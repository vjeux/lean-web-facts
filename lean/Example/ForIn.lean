import EcmaEngine.KernelProgram
import Facts.Pages.AnswerState
import Facts.Pages.ForInPage

/-!
# The names that a loop gives

`for (k in o)` over an object with any names, and the same on lean-web's machine for small objects. What a program does with each name of its props, of a style or of a cache can be proved about the list
`inOrder (namesOf ps)`. It could not be proved that the names always come as they were made, that a loop gives a name that is hidden, or one that came before (spec 025 FR5).
-/

namespace Example.ForIn

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect Facts Facts.Json Facts.Making Facts.Walking Facts.PlainObjects Facts.ForIn

/-- JavaScript in one engine, whose implementation answers nothing of its own. -/
def answers : Answers := fun _ _ _ => none
abbrev Js : Model := withAnswers .v8 answers

def text (s : Utf16) : Text := .ofLiteral s
def yes : Lang := ⟨.bool true, rfl⟩

/-- Names that are no array indices come in the order in which they were made, whatever they are. -/
example {H : HostOps Js} {cx : List Ref} {ag o : Ref} {σ : Js.Store} {above : List Ref} {ps : List (Text × Lang)} {proto : Value Js} (h : Loops σ o above ps) (named : ∀ s ∈ namesOf ps, indexOf s = none)
    (intrinsic : IsIntrinsic (M := Js) σ cx n%"ForInIteratorPrototype" proto) :
    EndsIn (Answers.program .v8).plain H cx ag σ n%"EnumerateObjectProperties" [.obj o] fun v τ => ∃ w : Walk Js, v = .obj w.it ∧ Gives τ w (namesOf ps) :=
  (answers_enumerates .v8 h intrinsic).imp fun _ _ ⟨w, e, begins⟩ => ⟨w, e, by have := begins.gives; rw [inOrder_eq named] at this; exact this⟩

/-- Each name comes once, in whatever order they come. -/
example {ps : List (Text × Lang)} : (inOrder (namesOf ps)).Perm (namesOf ps) := inOrder_perm _

/-! ## The order -/

def texts (ss : List Utf16) : List Text := ss.map text

#guard inOrder (texts [u%"b", u%"10", u%"a", u%"9", u%"07", u%"4294967294", u%"4294967295", u%"-1", u%"0"]) ==
  texts [u%"0", u%"9", u%"10", u%"4294967294", u%"b", u%"a", u%"07", u%"4294967295", u%"-1"]

-- Wrong statements: the names come as they were made, or sorted as texts.
#guard inOrder (texts [u%"b", u%"10", u%"a", u%"9"]) != texts [u%"b", u%"10", u%"a", u%"9"]
#guard inOrder (texts [u%"b", u%"10", u%"a", u%"9"]) != texts [u%"10", u%"9", u%"a", u%"b"]

/-! ## On the machine -/

/-- The engine without any answers of its own, for a run. -/
abbrev Engine : Model := model .v8

/-- The algorithms of a page's loop, with those of ES2026 that they call. -/
def program : Machine.Program := (lower standard parser).plain

/-- A realm with the two objects that the loop needs of it, and its execution context. -/
def realm : Ref × Engine.Store :=
  let (object, σ) := Engine.alloc Engine.empty n%"Object" [(n%"Prototype", .null), (n%"Extensible", .bool true)]
  let (iterator, σ) := Engine.alloc σ n%"Object" [(n%"Prototype", .null), (n%"Extensible", .bool true)]
  let (is, σ) := Engine.alloc σ n%"Record" [(n%"Object.prototype", .obj object), (n%"ForInIteratorPrototype", .obj iterator)]
  let (realm, σ) := Engine.alloc σ n%"Realm Record" [(n%"Intrinsics", .record is)]
  Engine.alloc σ n%"execution context" [(n%"Realm", .record realm)]

/-- What a call of an algorithm returns, and the store then. -/
def run (cx : Ref) (a : AlgId) (args : List (Value Engine)) (σ : Engine.Store) : Option (Value Engine × Engine.Store) :=
  match activate (M := Engine) program a args σ with
  | .ok (frame, σ) => go 20000 ⟨[frame], [cx], 0, σ, (), 0⟩
  | .error _ => none
where
  go : Nat → Config Engine host → Option (Value Engine × Engine.Store)
    | 0, _ => none
    | n + 1, c => match Machine.step program host c with
      | .next c => go n c
      | .done v c => some (v, c.store)
      | _ => none

/-- The names that the calls of `next` give until one says that it's at the end. `none` is a run that stopped. -/
def rest (cx it : Ref) : (calls : Nat) → Engine.Store → Option (List Text)
  | 0, _ => none
  | n + 1, σ => match run cx n%"%ForInIteratorPrototype.next%" [.obj it, .undefined] σ with
    | some (.normal (.obj r), σ) => match Engine.prop σ r (.str valueText), Engine.prop σ r (.str doneText) with
      | some (.data ⟨.undefined, _⟩ ..), some (.data ⟨.bool true, _⟩ ..) => some []
      | some (.data ⟨.str s, _⟩ ..), some (.data ⟨.bool false, _⟩ ..) => (rest cx it n σ).map (s :: ·)
      | _, _ => none
    | _ => none

/-- The names that a loop over an object gives: it has these properties, and its prototype has those. -/
def loop (own above : List (Utf16 × Bool)) : Option (List Text) :=
  let (cx, σ) := realm
  let make (proto : Value Engine) (ps : List (Utf16 × Bool)) (σ : Engine.Store) : Ref × Engine.Store :=
    let (o, σ) := Engine.alloc σ n%"Object" [(n%"Prototype", proto), (n%"Extensible", .bool true)]
    (o, Engine.setProps σ o (ps.map fun q => (.str (text q.1), .data yes true q.2 true)))
  let (proto, σ) := make .null above σ
  let (o, σ) := make (.obj proto) own σ
  match run cx n%"EnumerateObjectProperties" [.obj o] σ with
  | some (.obj it, σ) => rest cx it 20 σ
  | _ => none

#guard loop [(u%"b", true), (u%"2", true), (u%"a", true), (u%"1", true)] [] == some (texts [u%"1", u%"2", u%"b", u%"a"])
#guard loop [] [] == some []
-- Something above the object has names, too. One that the object has itself comes once, and hides the one above, also when it can't be seen itself.
#guard loop [(u%"a", true), (u%"c", false)] [(u%"b", true), (u%"a", true), (u%"c", true), (u%"d", false)] == some (texts [u%"a", u%"b"])

-- Wrong statements: the names come as they were made, one that can't be seen comes, and one comes twice.
#guard loop [(u%"b", true), (u%"2", true), (u%"a", true), (u%"1", true)] [] != some (texts [u%"b", u%"2", u%"a", u%"1"])
#guard loop [(u%"a", true), (u%"c", false)] [] != some (texts [u%"a", u%"c"])
#guard loop [(u%"a", true)] [(u%"a", true)] != some (texts [u%"a", u%"a"])

/-! ## On the page -/

/-- A script on the page with an answer, run until it asks for one. -/
def asking (src : String) : Option (Config (Page.M .v8) (Answers.hostOps (Page.M .v8))) :=
  let P := (Answers.program .v8).plain
  Answers.comesTo P 100000 (Answers.start .v8 P (Source.ofString src))

/-- What the script has printed by then. -/
def printed (src : String) : Option (List String) := (asking src).map fun c => (Host.Observation.ofLedger c.host.ledger "" .completed).effects.filterMap fun e => match e.effect with
  | .write _ bytes => String.fromUTF8? bytes
  | _ => none

/-- Whether the page's own objects are what the theorems ask for: there is a prototype for the iterator and for what `next` returns, a loop sees nothing of `Object.prototype`, and nothing is above that. -/
def isReady (src : String) : Bool := match asking src with
  | none => false
  | some c => match c.context.head? with
    | none => false
    | some context => match (Page.M .v8).field c.store context n%"Realm" with
      | .record realm => match (Page.M .v8).field c.store realm n%"Intrinsics" with
        | .record is => match (Page.M .v8).field c.store is n%"Object.prototype", (Page.M .v8).field c.store is n%"ForInIteratorPrototype" with
          | .obj object, .obj _ => match Store.cell? c.store object with
            | some cell => hidesAll cell && decide ((Page.M .v8).field c.store object n%"Prototype" = .null)
            | none => false
          | _, _ => false
        | _ => false
      | _ => false

def script : String := "(function () { const o = { b: 1, 2: 1, a: 1, 1: 1 }; let s = ''; for (const k in o) s += k + ','; for (const k in {}) s += k; print(s); answer(); })();"

#guard isReady script
#guard printed script == some ["1,2,b,a,\n"]

end Example.ForIn
