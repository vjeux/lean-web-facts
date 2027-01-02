import Ecma.Meta.Literal
import EcmaEngine.KernelProgram
import EcmaParse.Es2026.Parser
import Facts.PiecesCall
import Facts.PiecesSearch
import Facts.Relate
import Facts.Small
import Facts.SmallText
import Facts.Source

/-!
# A function of a script, for every piece of data

Here is all that a theorem about one function of a script has in common with the others: a realm of ES2026 in the engine of V8, in which the script is run, the search for the pieces, and the check.
Somebody who proves something about his function writes the script, the forms of what its functions get, and the small program that he expects, and lets the kernel compare that (`found`). Then
`call_loaded` says it of every call in a real run, and `call_put` says that there is such a call for all data (spec 031 FR10, FR11). `lean/Example/Recursion.lean` and `lean/Example/NewObjects.lean`
show how it's used.

Nobody has to trust what is defined here but `load`, which says what such a theorem is about.
-/

namespace Facts.Pieces.Loaded

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

/-! ## A realm with a script -/

/-- JavaScript in the engine of V8, which answers nothing of its own. -/
def answers : Answers := fun _ _ _ => none
abbrev Js : Model := withAnswers .v8 answers

instance : AnswersFilled answers := inferInstanceAs (AnswersFilled fun _ _ _ => none)
instance : AnswersGrow answers := inferInstanceAs (AnswersGrow fun _ _ _ => none)

/-- The code units of a text, and the String of JavaScript. -/
def chars (s : String) : List Nat := Source.ofString s
def str (s : String) : Text := Js.strOfUnits (chars s)

/-- How long a String can be in this engine. -/
def longest : Nat := Js.limits.stringLength

/-- A host with a global object of its own and nothing on it. -/
def host : HostOps Js where
  State := Unit
  Choice := Unit
  op := fun alg _ _ σ s =>
    match Nat.beq alg n%"HostRequiresGlobalObject" || Nat.beq alg n%"HostRequiresGlobalThis" with
    | true => .value (.bool false) σ s
    | false => match Nat.beq alg n%"HostDefineGlobalProperties" with
      | true => .value (.enum n%"unused") σ s
      | false => .stop (.unsupported alg)

def parser : ParserOps := EcmaParse.Es2026.edition.ops

/-- ES2026. -/
def standard : Machine.Program := lower Ecma.Gen.Es2026.program parser

/-- How many steps an algorithm of the standard gets at most. -/
def enough : Nat := 1000000

/-- Runs one algorithm of the standard to its end. -/
def perform (P : Machine.Program) (a : AlgId) (args : List (Value Js)) (c : Config Js host) : Option (Value Js × Config Js host) :=
  match activate P a args c.store with
  | .ok (f, σ) => match Machine.run enough P host { c with frames := [f], store := σ } [] with
    | .done (.completion t v _) c _ => match Nat.beq t n%"normal" with
      | true => some (v, c)
      | false => none
    | .done v c _ => some (v, c)
    | _ => none
  | .error _ => none

/-- A realm of ES2026 (§9.6). -/
def realm (P : Machine.Program) : Option (Config Js host) := match start P host n%"InitializeHostDefinedRealm" [] () with
  | .ok c => match Machine.run enough P host c [] with
    | .done _ c _ => some c
    | _ => none
  | .error _ => none

/-- A field of a Record or an object. -/
def fieldOf (c : Config Js host) (v : Value Js) (f : Name) : Value Js := match v with
  | .record r | .obj r => c.store.field r f
  | _ => .absent

/-- The realm of the running execution context. -/
def realmOf (c : Config Js host) : Value Js := match c.context with
  | top :: _ => c.store.field top n%"Realm"
  | [] => .absent

/-- Makes a realm, parses the script (§16.1.5), runs it in the realm (§16.1.6), and looks for a function with this name in the global object. -/
def load (P : Machine.Program) (script name : String) : Option (Ref × Config Js host) :=
  match realm P with
  | some c => match perform P n%"ParseScript" [.text (str script), realmOf c, .undefined] c with
    | some (script, c) => match perform P n%"ScriptEvaluation" [script] c with
      | some (_, c) => match perform P n%"Get" [fieldOf c (realmOf c) n%"GlobalObject", .str (str name)] c with
        | some (.obj f, c) => some (f, c)
        | _ => none
      | none => none
    | none => none
  | none => none

/-- The prototypes of all objects and of all Arrays. -/
def prototypes (c : Config Js host) : Option Protos :=
  let intrinsics := fieldOf c (realmOf c) n%"Intrinsics"
  match fieldOf c intrinsics n%"Object.prototype", fieldOf c intrinsics n%"Array.prototype" with
  | .obj object, .obj array => some { object, array }
  | _, _ => none

/-! ## What its functions do -/

/-- What the search has to know of a function: its name, the forms of what it gets, those of what it returns, and how many execution contexts it has at most, without those of the calls in it. -/
structure Told where
  name : String
  forms : List (List Form)
  results : List Form := [.any]
  height : Nat := 4

/-- The function that has this name in its property *"name"*, wherever it is in the store. -/
def functionNamed (σ : Store) (name : Text) : Option Ref := (List.range σ.size).find? fun r => match σ.cell? r with
  | some c => c.fields.any (fun f => Nat.beq f.1 n%"ECMAScriptCode") && c.props.toList.any fun p => match p with
    | (.str k, .data v _ _ _) => decide (k = str "name") && decide (v.val = .str name)
    | _ => false
  | none => false

def world (P : Machine.Program) (G : Ground) (O : Protos) (c : Config Js host) : World .v8 answers := { P := P.plain, ss := [], ground := G, agent := c.agent, protos := O, budget := 100000 }

/-- The pieces, as the search finds them. The first one is a call of the function at `f` from outside, with `n` arguments. -/
def pieces (P : Machine.Program) (G : Ground) (O : Protos) (f : Ref) (c : Config Js host) (told : List Told) (n : Nat) : Except String (List Piece) := do
  let W := world P G O c
  let (l, σ) := Js.alloc c.store n%"List" []
  let call : Config Js nobody := ⟨[callFrame P.plain f l 0], c.context, c.agent, Js.setElems σ l (List.replicate n .undefined), (), 0⟩
  let hints := told.filterMap fun t => (functionNamed c.store (str t.name)).map fun f => { function := f, forms := t.forms, results := t.results, height := t.height : Hint }
  match ← search W hints call with
  | q :: ps => return q.calling W f c.context n :: ps
  | [] => throw "no piece"

/-- What the function with this name does, when it's called with `n` arguments, and the check says yes. -/
def found (P : Machine.Program) (script name : String) (told : List Told) (n : Nat) : Option (List Part) :=
  match load P script name with
  | some (f, c) => match Ground.of c.store, prototypes c with
    | some G, some O => match pieces P G O f c told n with
      | .ok ps => match ps.all (checkPiece (world P G O c) ps) && Nat.blt f G.store.size && c.context.all (fun r => Nat.blt r G.store.size) with
        | true => small ps
        | false => none
      | .error _ => none
    | _, _ => none
  | none => none

/-- What the search finds, for people: the small program, or why there is none. -/
def report (script name : String) (told : List Told) (n : Nat) : String :=
  match load standard script name with
  | some (f, c) => match Ground.of c.store, prototypes c with
    | some G, some O => match pieces standard G O f c told n with
      | .ok ps =>
        let refused := (ps.zipIdx.filter fun (q, _) => !checkPiece (world standard G O c) ps q).map (·.2)
        (if refused.isEmpty then "" else s!"The check says no to the pieces {refused}.\n") ++ (match small ps with
          | some code => showCode code
          | none => "There is a value that a small program can't say.\n")
      | .error e => s!"The search stops: {e}\n"
    | _, _ => "The loaded script isn't closed, or has no prototypes.\n"
  | none => s!"The script can't be loaded, or has no function {name}.\n"

/-- What `found` says of the loaded script. -/
theorem found_spec {P : Machine.Program} {script name : String} {told : List Told} {n : Nat} {code : List Part} (h : found P script name told n = some code) :
    ∃ (f : Ref) (c : Config Js host) (G : Ground) (O : Protos) (q : Piece) (ps : List Piece), load P script name = some (f, c) ∧ G.store = c.store ∧ prototypes c = some O ∧ ps[0]? = some (q.calling (world P G O c) f c.context n) ∧
      (∀ q ∈ ps, checkPiece (world P G O c) ps q = true) ∧ (f : Nat) < G.store.size ∧ (∀ r ∈ c.context, (r : Nat) < G.store.size) ∧ small ps = some code := by
  unfold found at h
  split at h
  case h_2 => cases h
  next f c hl =>
  split at h
  case h_2 => cases h
  next G O hG ho =>
  split at h
  case h_2 => cases h
  next ps hp =>
  split at h
  case h_2 => cases h
  next good =>
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at good
  have store : G.store = c.store := by
    unfold Ground.of at hG
    split at hG
    · cases hG; rfl
    · cases hG
  obtain ⟨q, hq⟩ : ∃ q : Piece, ps[0]? = some (q.calling (world P G O c) f c.context n) := by
    simp only [pieces, bind, Except.bind] at hp
    split at hp
    · cases hp
    · next v hv =>
      split at hp
      · next q qs => cases hp; exact ⟨q, rfl⟩
      · cases hp
  exact ⟨f, c, G, O, q, ps, hl, store, ho, hq, good.1.1, good.1.2, good.2, h⟩

/-- spec 031 FR10, FR11: a call of a function of a script, in a real run. The script was loaded in a new realm, and its function is at `f`. Then the run has gone on to any store that still has all of that
as it was. Whoever calls the function does so from the context of the realm, with values that stand for the data `ds`. Parts of these can be one object. When the small program gives `r` for them, the
call returns a value that stands for `r`, which can be a new object, and changes nothing that was there, whatever the host is. -/
theorem call_loaded {script name : String} {told : List Told} {n : Nat} {code : List Part} (checked : found standard script name told n = some code) {f : Ref} {c : Config Js host}
    (loaded : load standard script name = some (f, c)) {O : Protos} (ho : prototypes c = some O) {ds : List Data} {r : Data} {fuel room : Nat} (gives : runs .v8 answers nothingKnown code fuel 0 room ds = some [r])
    {more : List Ref} (deep : room + more.length < 10000) {τ : Store} (later : Grows c.store τ) {l : Ref} {e : Cell} {args : List Lang} (size : args.length = n) (same : ds.length = args.length)
    (hl : c.store.size ≤ (l : Nat)) (he : τ.cell? l = some e) (is : IsList e (args.map (·.val)))
    (stands : ∀ (i : Nat) (w : Lang) (d : Data), args[i]? = some w → ds[i]? = some d → Stands .same O (beside c.store.size l τ) w.val d) (H : HostOps Js) :
    Returns (p := .v8) (answers := answers) standard.plain H (c.context ++ more) c.agent τ f l fun u τ' => Grows τ τ' ∧ Stands .same O (beside c.store.size l τ') u r := by
  obtain ⟨f', c', G, O', q, ps, hl', store, ho', first, good, hf, hcx, hsmall⟩ := found_spec checked
  cases loaded.symm.trans hl'
  cases ho.symm.trans ho'
  subst size
  rw [← store] at later hl stands ⊢
  exact call_right (p := .v8) (answers := answers) (W := world standard G O c) (τ := τ) (more := more) (ds := ds) (args := args) (fun _ h => by cases h) (isPlain_plain standard) good first
    (known := nothingKnown) (fun h => by cases h) (run_small hsmall gives) later hf hcx hl he is same stands deep H

/-! ## There is such a call for all data -/

mutual
/-- Whether some data can be in a store: each value without parts is one of the language, no Array is too long, and nothing is only what is in something. -/
def isOfLanguage : Data → Bool
  | .val v => v.isLanguageValue
  | .object ps => areOfLanguage ps
  | .list ds => decide (ds.length ≤ mostLength) && allOfLanguage ds
  | .content _ => false
def areOfLanguage : List (Text × Data) → Bool
  | [] => true
  | (_, d) :: ps => isOfLanguage d && areOfLanguage ps
def allOfLanguage : List Data → Bool
  | [] => true
  | d :: ds => isOfLanguage d && allOfLanguage ds
end

mutual
/-- Puts some data into a store: a value that stands for it, and the store with its objects. -/
def put (O : Protos) : Data → Store → Lang × Store
  | .val v, σ => (if h : v.isLanguageValue = true then ⟨v, h⟩ else ⟨.undefined, rfl⟩, σ)
  | .object ps, σ =>
    let (vs, σ) := putParts O ps σ
    (⟨.obj (σ.size + 1), rfl⟩, grown σ [listCell.cell, objectCell (objectFields O.object σ.size) (named ((ps.map (·.1)).zip vs))])
  | .list ds, σ =>
    let (vs, σ) := putAll O ds σ
    (⟨.obj (σ.size + 1), rfl⟩, grown σ [listCell.cell, objectCell (arrayFields O.array σ.size) (elements vs)])
  | .content _, σ => (⟨.undefined, rfl⟩, σ)
def putParts (O : Protos) : List (Text × Data) → Store → List Lang × Store
  | [], σ => ([], σ)
  | (_, d) :: ps, σ =>
    let (v, σ) := put O d σ
    let (vs, σ) := putParts O ps σ
    (v :: vs, σ)
def putAll (O : Protos) : List Data → Store → List Lang × Store
  | [], σ => ([], σ)
  | d :: ds, σ =>
    let (v, σ) := put O d σ
    let (vs, σ) := putAll O ds σ
    (v :: vs, σ)
end

theorem grown_grows (σ : Store) (cs : List Cell) : Grows σ (grown σ cs) :=
  ⟨by rw [grown_size]; exact Nat.le_add_right _ _, fun r hr => by rw [grown_cell, ite_eq_left hr]⟩

mutual
theorem put_grows (O : Protos) : ∀ (d : Data) (σ : Store), Grows σ (put O d σ).2
  | .val _, _ => .refl _
  | .object ps, σ => (putParts_grows O ps σ).trans (grown_grows _ _)
  | .list ds, σ => (putAll_grows O ds σ).trans (grown_grows _ _)
  | .content _, _ => .refl _
theorem putParts_grows (O : Protos) : ∀ (ps : List (Text × Data)) (σ : Store), Grows σ (putParts O ps σ).2
  | [], σ => .refl σ
  | (_, d) :: ps, σ => (put_grows O d σ).trans (putParts_grows O ps _)
theorem putAll_grows (O : Protos) : ∀ (ds : List Data) (σ : Store), Grows σ (putAll O ds σ).2
  | [], σ => .refl σ
  | d :: ds, σ => (put_grows O d σ).trans (putAll_grows O ds _)
end

theorem putParts_length (O : Protos) : ∀ (ps : List (Text × Data)) (σ : Store), (putParts O ps σ).1.length = ps.length
  | [], _ => rfl
  | _ :: ps, _ => congrArg Nat.succ (putParts_length O ps _)

theorem putAll_length (O : Protos) : ∀ (ds : List Data) (σ : Store), (putAll O ds σ).1.length = ds.length
  | [], _ => rfl
  | _ :: ds, _ => congrArg Nat.succ (putAll_length O ds _)

/-- The two cells of an object that is put behind a store are there in every later one. -/
theorem put_cells {σ τ : Store} {c d : Cell} {m l : Nat} (hm : m ≤ σ.size) (hg : Grows (grown σ [c, d]) τ) (hl : (grown σ [c, d]).size ≤ l) :
    beside m l τ (σ.size + 1) = some d ∧ beside m l τ σ.size = some c ∧ Grows σ τ ∧ σ.size ≤ l := by
  have size : (grown σ [c, d]).size = σ.size + 2 := grown_size _ _
  have at_ (j : Nat) (hj : j < 2) : beside m l τ (σ.size + j) = [c, d][j]? := by
    rw [show beside m l τ (σ.size + j) = τ.cell? (σ.size + j) from ite_eq_right (by omega), hg.same _ (by omega), grown_cell, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  exact ⟨at_ 1 (by omega), at_ 0 (by omega), (grown_grows _ _).trans hg, by omega⟩

mutual
/-- The value that was put there stands for the data, in that store and in every later one. -/
theorem put_stands (O : Protos) {τ : Store} {m l : Nat} : ∀ (d : Data) (σ : Store), isOfLanguage d = true → m ≤ σ.size → Grows (put O d σ).2 τ → (put O d σ).2.size ≤ l → Stands .same O (beside m l τ) (put O d σ).1.val d
  | .val v, σ, hd, _, _, _ => by
    have hd : v.isLanguageValue = true := hd
    have is : (put O (.val v) σ).1.val = v := by simp only [put, hd, dite_true]
    rw [is]
    have := Stands.val (B := .same) (O := O) (Φ := beside m l τ) v
    rwa [Filling.same_val] at this
  | .object ps, σ, hd, hm, hg, hl => by
    have grows := putParts_grows O ps σ
    obtain ⟨h₁, h₂, h₃, h₄⟩ := put_cells (Nat.le_trans hm grows.size) hg hl
    exact .object h₁ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ h₂ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (putParts_length O ps σ) fun i s d w hp hw => putParts_stands O ps σ hd hm h₃ h₄ i s d w hp hw
  | .list ds, σ, hd, hm, hg, hl => by
    have grows := putAll_grows O ds σ
    obtain ⟨few, hd⟩ := Bool.and_eq_true_iff.1 hd
    obtain ⟨h₁, h₂, h₃, h₄⟩ := put_cells (Nat.le_trans hm grows.size) hg hl
    exact .list h₁ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ h₂ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (putAll_length O ds σ) (of_decide_eq_true few) fun i d w hp hw => putAll_stands O ds σ hd hm h₃ h₄ i d w hp hw
  | .content _, _, hd, _, _, _ => by cases hd
theorem putParts_stands (O : Protos) {τ : Store} {m l : Nat} : ∀ (ps : List (Text × Data)) (σ : Store), areOfLanguage ps = true → m ≤ σ.size → Grows (putParts O ps σ).2 τ → (putParts O ps σ).2.size ≤ l →
    ∀ (i : Nat) (s : Text) (d : Data) (w : Lang), ps[i]? = some (s, d) → (putParts O ps σ).1[i]? = some w → Stands .same O (beside m l τ) w.val d
  | [], _, _, _, _, _ => fun _ _ _ _ hp => by cases hp
  | (t, e) :: ps, σ, hd, hm, hg, hl => fun i s d w hp hw => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 hd
    have g₁ := put_grows O e σ
    have g₂ := putParts_grows O ps (put O e σ).2
    cases i with
    | zero => cases hp; cases hw; exact put_stands O e σ h₁ hm (g₂.trans hg) (Nat.le_trans g₂.size hl)
    | succ i => exact putParts_stands O ps _ h₂ (Nat.le_trans hm g₁.size) hg hl i s d w hp hw
theorem putAll_stands (O : Protos) {τ : Store} {m l : Nat} : ∀ (ds : List Data) (σ : Store), allOfLanguage ds = true → m ≤ σ.size → Grows (putAll O ds σ).2 τ → (putAll O ds σ).2.size ≤ l →
    ∀ (i : Nat) (d : Data) (w : Lang), ds[i]? = some d → (putAll O ds σ).1[i]? = some w → Stands .same O (beside m l τ) w.val d
  | [], _, _, _, _, _ => fun _ _ _ hp => by cases hp
  | e :: ds, σ, hd, hm, hg, hl => fun i d w hp hw => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 hd
    have g₁ := put_grows O e σ
    have g₂ := putAll_grows O ds (put O e σ).2
    cases i with
    | zero => cases hp; cases hw; exact put_stands O e σ h₁ hm (g₂.trans hg) (Nat.le_trans g₂.size hl)
    | succ i => exact putAll_stands O ds _ h₂ (Nat.le_trans hm g₁.size) hg hl i d w hp hw
end

/-- What a store has at an address where a value that stands for some data was returned: the value, and the store behind the call. -/
abbrev ReturnsFor (O : Protos) (c : Config Js host) (l : Ref) (r : Data) (u : Val sorts) (τ : Store) : Prop := Stands .same O (beside c.store.size l τ) u r

/-- A script is loaded, some data are put into the store, and a function of the script is called with them: what it returns stands for `r`. -/
def CallGives (script name : String) (ds : List Data) (r : Data) : Prop :=
  ∃ (f : Ref) (c : Config Js host) (O : Protos), load standard script name = some (f, c) ∧ prototypes c = some O ∧
    ∀ H : HostOps Js, Returns (p := .v8) (answers := answers) standard.plain H c.context c.agent (grown (putAll O ds c.store).2 [{ listCell.cell with last := ((putAll O ds c.store).1.map (·.val)).toArray }]) f
      (putAll O ds c.store).2.size (ReturnsFor O c (putAll O ds c.store).2.size r)

/-- spec 031 FR10: for all data for which the small program gives something, there is such a call. So no theorem about the small program speaks of nothing. -/
theorem call_put {script name : String} {told : List Told} {n : Nat} {code : List Part} (checked : found standard script name told n = some code) {ds : List Data} {r : Data} {fuel room : Nat}
    (gives : runs .v8 answers nothingKnown code fuel 0 room ds = some [r]) (deep : room < 10000) (size : ds.length = n) (language : allOfLanguage ds = true) : CallGives script name ds r := by
  obtain ⟨f, c, G, O, -, -, loaded, -, ho, -⟩ := found_spec checked
  refine ⟨f, c, O, loaded, ho, fun H => ?_⟩
  have grows := putAll_grows O ds c.store
  let args : Cell := { listCell.cell with last := ((putAll O ds c.store).1.map (·.val)).toArray }
  have here : (grown (putAll O ds c.store).2 [args]).cell? (putAll O ds c.store).2.size = some args := by rw [grown_cell, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self]; rfl
  have right := call_loaded checked loaded ho gives (more := []) (by simpa using deep) (grows.trans (grown_grows _ _)) ((putAll_length O ds c.store).trans size) (putAll_length O ds c.store).symm grows.size here
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun i w d hw hd => putAll_stands O ds c.store language (Nat.le_refl _) (grown_grows _ _) (Nat.le_refl _) i d w hd hw) H
  rw [List.append_nil] at right
  intro to a pc L dst below hq
  obtain ⟨u, τ', k, ⟨_, h⟩, goes⟩ := right to a pc L dst below hq
  exact ⟨u, τ', k, h, goes⟩

/-! ## For the kernel

The kernel gets the algorithms that are run as literal code. Which ones these are is found by a run with some data. -/

def calledBy (a : AlgId) (args : List (Value Js)) (c : Config Js host) (seen : List AlgId) : List AlgId :=
  match activate standard a args c.store with
  | .ok (f, σ) => Meta.calledBy standard 1000000 { c with frames := [f], store := σ } 0 seen
  | .error _ => seen

/-- The algorithms that run when a script is loaded, and its function is called with each of some lists of arguments. -/
def used (script name : String) (samples : List (List Data)) : List AlgId := Id.run do
  let mut seen := match start standard host n%"InitializeHostDefinedRealm" [] () with
    | .ok c => Meta.calledBy standard 1000000 c 0 []
    | .error _ => []
  let some c := realm standard | return seen
  seen := calledBy n%"ParseScript" [.text (str script), realmOf c, .undefined] c seen
  let some (read, c) := perform standard n%"ParseScript" [.text (str script), realmOf c, .undefined] c | return seen
  seen := calledBy n%"ScriptEvaluation" [read] c seen
  let some (f, c) := load standard script name | return seen
  seen := calledBy n%"Get" [fieldOf c (realmOf c) n%"GlobalObject", .str (str name)] c seen
  let some O := prototypes c | return seen
  for ds in samples do
    let (vs, σ) := putAll O ds c.store
    let (l, σ) := Js.alloc σ n%"List" []
    seen := calledBy callOf [.obj f, .undefined, .list l] { c with store := Js.setElems σ l (vs.map (·.val)) } seen
  return seen

end Facts.Pieces.Loaded
