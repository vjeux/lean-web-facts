import Ecma.Meta.Decide
import Ecma.Meta.Literal
import EcmaEngine.KernelProgram
import EcmaParse.Es2026.Parser
import Facts.PiecesCall
import Facts.PiecesSearch
import Facts.Relate
import Facts.Source

/-!
# A function that calls itself, for every tree

A script has a function that prints a tree, and calls itself for the parts. The last theorem, `render_prints`, says what a call of it returns, for every tree: its text as HTML. `render_right` says it
for any store in which such a call can happen.

The theorem speaks of the script's own text and of ES2026 as lean-web has it, in the engine of V8. There is nothing in it but Lean, and the kernel alone checks all of it (spec 031 FR10, DEC-3).
There are two halves:

1. `checked`: the kernel makes a realm, parses the script and runs it. Then it runs the function once for each form of its argument, with unknowns in the place of the parts, and compares what it does
   with a small program, `render`. Where the function calls itself, the run doesn't go into that call.
2. `prints`: that small program gives the tree's text. This is an induction over the tree, and knows no JavaScript.

That the two go together for a tree of any size is `Facts.Pieces.pieces_right`.
-/

namespace Example.Recursion

open Ecma Ecma.Machine EcmaEngine Facts Facts.Exact Facts.Pieces Facts.Json

/-- The script. -/
def script : String := "function render(node) {
  if (node === null) return \"\";
  if (typeof node === \"string\") return node;
  return \"<\" + node.tag + \">\" + render(node.child) + \"</\" + node.tag + \">\" + render(node.next);
}"

/-! ## Trees -/

/-- A tree: nothing, a text, or an element with its tag, what is in it, and what comes behind it. A text is any String of JavaScript. -/
inductive Tree where
  | nothing
  | text (t : Text)
  | element (tag : Text) (child next : Tree)

/-- The code units of a text. -/
def chars (s : String) : List Nat := Source.ofString s

/-- Its text as HTML, in code units. -/
def Tree.html : Tree → List Nat
  | .nothing => []
  | .text t => t.units
  | .element tag child next => chars "<" ++ tag.units ++ chars ">" ++ child.html ++ chars "</" ++ tag.units ++ chars ">" ++ next.html

/-- How many calls of the function are in each other. -/
def Tree.depth : Tree → Nat
  | .nothing | .text _ => 1
  | .element _ child next => 1 + max child.depth next.depth

/-- JavaScript in the engine of V8, which answers nothing of its own. -/
def answers : Answers := fun _ _ _ => none
abbrev Js : Model := withAnswers .v8 answers

/-- A String of JavaScript. -/
def str (s : String) : Text := Js.strOfUnits (chars s)

/-- A tree as the script gets it: *null*, a String, or an object with three properties. -/
def Tree.data : Tree → Data
  | .nothing => .val .null
  | .text t => .val (.str t)
  | .element tag child next => .object [(str "tag", .val (.str tag)), (str "child", child.data), (str "next", next.data)]

/-! ## What the function does, as a small program -/

/-- How long a String can be in this engine. -/
def longest : Nat := Js.limits.stringLength

/-- How long the text at a place is. -/
def long (i : Nat) : Atom := .app .length (.of [.at i])
def plus (a b : Atom) : Atom := .app .sum (.of [a, b])

/-- It goes on when a number is less than another one. Otherwise nothing is said: a String would be too long for the engine. -/
def whenLess (a : Atom) (n : Int) (rest : Prog) : Prog := .ask .less (.of [a, .int n]) rest .nothing

/-- For an element. At the places 0, 1 and 2 are its tag, what is in it, and what comes behind it. At 3 and 4 is what the two calls give. -/
def element : Prog :=
  whenLess (long 0) 536870888 <|
  whenLess (long 0) 536870887 <|
  .call 1 [.atom (.at 1)] 1 <|
  whenLess (plus (long 0) (long 3)) 536870887 <|
  whenLess (plus (long 0) (long 3)) 536870885 <|
  whenLess (plus (long 0) (plus (long 0) (long 3))) 536870885 <|
  whenLess (plus (long 0) (plus (long 0) (long 3))) 536870884 <|
  .call 1 [.atom (.at 2)] 1 <|
  whenLess (plus (long 0) (plus (long 3) (plus (long 0) (long 4)))) 536870884 <|
  .give (.atom (.app .concat (.of [.text (chars "<"), .at 0, .text (chars ">"), .at 3, .text (chars "</"), .at 0, .text (chars ">"), .at 4])))

/-- The forms that a node can have. -/
def forms : List (List Pieces.Form) := [[.exactly ⟨.null, rfl⟩], [.text longest], [.object [(str "tag", .text longest), (str "child", .any), (str "next", .any)]]]

/-- A call of `render`. It has four execution contexts at most, without those of the calls in it. -/
def render : Part where
  height := 4
  cases := forms.zip [.give (.atom (.text [])), .give (.atom (.at 0)), element]

/-- The first call comes from outside, and the others from the function itself. They do the same. -/
def code : List Part := [render, render]

/-! ## The first half: the machine does that

Nobody has to trust what is defined here but `load`, which says what the theorem is about. -/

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

/-- Runs one algorithm of the standard to its end. -/
def perform (P : Machine.Program) (a : AlgId) (args : List (Value Js)) (c : Config Js host) : Option (Value Js × Config Js host) :=
  match activate P a args c.store with
  | .ok (f, σ) => match run 100000 P host { c with frames := [f], store := σ } [] with
    | .done (.completion t v _) c _ => match Nat.beq t n%"normal" with
      | true => some (v, c)
      | false => none
    | .done v c _ => some (v, c)
    | _ => none
  | .error _ => none

/-- A realm of ES2026 (§9.6). -/
def realm (P : Machine.Program) : Option (Config Js host) := match start P host n%"InitializeHostDefinedRealm" [] () with
  | .ok c => match run 100000 P host c [] with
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

/-- Makes a realm, parses the script (§16.1.5), runs it in the realm (§16.1.6), and looks for the function `render` in the global object. -/
def load (P : Machine.Program) : Option (Ref × Config Js host) :=
  match realm P with
  | some c => match perform P n%"ParseScript" [.text (str script), realmOf c, .undefined] c with
    | some (script, c) => match perform P n%"ScriptEvaluation" [script] c with
      | some (_, c) => match perform P n%"Get" [fieldOf c (realmOf c) n%"GlobalObject", .str (str "render")] c with
        | some (.obj f, c) => some (f, c)
        | _ => none
      | none => none
    | none => none
  | none => none

/-- The prototypes of all objects and of all Arrays. -/
def prototypes (c : Config Js host) : Option Protos :=
  let all := fieldOf c (realmOf c) n%"Intrinsics"
  match fieldOf c all n%"Object.prototype", fieldOf c all n%"Array.prototype" with
  | .obj o, .obj a => some ⟨o, a⟩
  | _, _ => none

def world (P : Machine.Program) (G : Ground) (O : Protos) (c : Config Js host) : World .v8 answers := { P := P.plain, ss := [], ground := G, agent := c.agent, protos := O, budget := 100000 }

/-- The pieces, as the search finds them. The first one is a call from outside. -/
def pieces (P : Machine.Program) (G : Ground) (O : Protos) (f : Ref) (c : Config Js host) : List Piece :=
  let W := world P G O c
  let (l, σ) := Js.alloc c.store n%"List" []
  let call : Config Js nobody := ⟨[callFrame P.plain f l 0], c.context, c.agent, Js.setElems σ l [.undefined], (), 0⟩
  match search W [{ function := f, forms, height := 4, gives := .string longest }] call with
  | .ok (q :: ps) => q.calling W f c.context 1 :: ps
  | _ => []

/-- What the function does, when the check says yes. -/
def found (P : Machine.Program) : Option (List Part) :=
  match load P with
  | some (f, c) => match Ground.of c.store, prototypes c with
    | some G, some O => match (pieces P G O f c).all (checkPiece (world P G O c) (pieces P G O f c)) && Nat.blt f G.store.size && c.context.all (fun r => Nat.blt r G.store.size) with
      | true => small (pieces P G O f c)
      | false => none
    | _, _ => none
  | none => none

/-! ### For the kernel

The kernel gets the algorithms that are run as literal code. Which ones these are is found by a run with a small tree. -/

def calledBy (a : AlgId) (args : List (Value Js)) (c : Config Js host) (seen : List AlgId) : List AlgId :=
  match activate standard a args c.store with
  | .ok (f, σ) => Meta.calledBy standard 100000 { c with frames := [f], store := σ } 0 seen
  | .error _ => seen

def used : List AlgId := Id.run do
  let mut seen := match start standard host n%"InitializeHostDefinedRealm" [] () with
    | .ok c => Meta.calledBy standard 100000 c 0 []
    | .error _ => []
  let some c := realm standard | return seen
  seen := calledBy n%"ParseScript" [.text (str script), realmOf c, .undefined] c seen
  let some (read, c) := perform standard n%"ParseScript" [.text (str script), realmOf c, .undefined] c | return seen
  seen := calledBy n%"ScriptEvaluation" [read] c seen
  let some (f, c) := load standard | return seen
  seen := calledBy n%"Get" [fieldOf c (realmOf c) n%"GlobalObject", .str (str "render")] c seen
  let some O := prototypes c | return seen
  let (l, σ) := Js.alloc c.store n%"List" []
  let (r, σ) := Js.alloc σ n%"Object" (objectFields O.object l)
  let parts : List (String × LanguageValue sorts) := [("tag", ⟨.str (str "b"), rfl⟩), ("child", ⟨.null, rfl⟩), ("next", ⟨.str (str "text"), rfl⟩)]
  let σ := parts.foldl (fun σ p => Js.setProp σ r (.str (str p.1)) (.data p.2 true true true)) σ
  let (l, σ) := Js.alloc σ n%"List" []
  return calledBy callOf [.obj f, .undefined, .list l] { c with store := Js.setElems σ l [.obj r] } seen

literal_program Steps := lower Ecma.Gen.Es2026.program parser for used

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The kernel has run the script and its function, and has found that it does what `render` says. -/
theorem checked : found standard = some code := by
  rw [standard, Steps.eq_lower]
  kernel_computes

/-! ## The second half: the small program gives the tree's text -/

section
variable {env : List Data} {call : Nat → Nat → List Data → Option Data} {room : Nat}

theorem length_eq (s : Text) : s.length = s.units.length := Js.laws.strLength_eq s

theorem long_at {i : Nat} {s : Text} (h : env[i]? = some (.val (.str s))) : atomIn .v8 answers env (long i) = some (.math (.int s.units.length)) := by
  have len : Js.strLength s = s.units.length := length_eq s
  simp only [long, atomIn, atomsIn, Atoms.of, h, isFree, ite_true, Op.value, len]; rfl

theorem plus_at {a b : Atom} {m n : Int} (ha : atomIn .v8 answers env a = some (.math (.int m))) (hb : atomIn .v8 answers env b = some (.math (.int n))) :
    atomIn .v8 answers env (plus a b) = some (.math (.int (m + n))) := by
  simp only [plus, atomIn, atomsIn, Atoms.of, ha, hb, Op.value, isFree, ite_true]; rfl

theorem whenLess_run {a : Atom} {m n : Int} {rest : Prog} (ha : atomIn .v8 answers env a = some (.math (.int m))) (lt : m < n) :
    (whenLess a n rest).run .v8 answers call room env = rest.run .v8 answers call room env := by
  simp only [whenLess, Prog.run, atomIn, atomsIn, Atoms.of, ha, Op.value, isFree, ite_true, decide_eq_true lt]

theorem call_run {i j : Nat} {rest : Prog} {d r : Data} (hj : env[j]? = some d) (hc : call i (room - 1) [d] = some r) :
    (Prog.call i [.atom (.at j)] 1 rest).run .v8 answers call room env = rest.run .v8 answers call room (env ++ [r]) := by
  simp only [Prog.run, argsData, Arg.data, hj, hc]

/-- A call does what `render` says for the form that fits. -/
theorem one_call {n i : Nat} {ds : List Data} {prog : Prog} (hi : i < 2) (hr : 4 ≤ room) (hc : caseOf render.cases ds = some (env, prog)) :
    runs .v8 answers nothingKnown code (n + 1) i room ds = prog.run .v8 answers (runs .v8 answers nothingKnown code n) room env := by
  have at_ : code[i]? = some render := by
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  have high : Nat.ble render.height room = true := Nat.ble_eq.mpr hr
  simp only [runs, nothingKnown, at_, high, hc]

end

theorem concat_units {ss : List Text} : (Prim.concatAll (M := Js) 64 ss).units = ss.flatMap Text.units := EcmaEngine.StringCorrect.concatAll_units (M := Js) 64 ss

/-- spec 031 DEC-3: for every tree for which there is room, the small program gives its text as HTML. This is an induction over the tree, and knows no JavaScript. -/
theorem prints : ∀ (t : Tree) {n room i : Nat}, i < 2 → t.depth ≤ n → t.depth + 3 ≤ room → t.html.length ≤ longest →
    ∃ s : Text, runs .v8 answers nothingKnown code n i room [t.data] = some (.val (.str s)) ∧ s.units = t.html
  | t, 0, _, _, _, hn, _, _ => by cases t <;> simp only [Tree.depth] at hn <;> omega
  | .nothing, n + 1, room, i, hi, _, hr, _ => by
    refine ⟨.ofUnits [], ?_, rfl⟩
    rw [one_call (env := []) (prog := .give (.atom (.text []))) hi (by simp only [Tree.depth] at hr; omega) rfl]
    rfl
  | .text t, n + 1, room, i, hi, _, hr, short => by
    have short : t.length ≤ longest := by rw [length_eq]; exact short
    have fits : caseOf render.cases [(Tree.text t).data] = some ([.val (.str t)], .give (.atom (.at 0))) := by
      simp only [Tree.data, render, forms, List.zip_cons_cons, caseOf, allParts, Form.parts, ite_eq_left short]; rfl
    exact ⟨t, by rw [one_call hi (by simp only [Tree.depth] at hr; omega) fits]; rfl, rfl⟩
  | .element tag child next, n + 1, room, i, hi, hn, hr, short => by
    simp only [Tree.depth] at hn hr
    simp only [Tree.html, List.length_append] at short
    rw [show (chars "<").length = 1 from rfl, show (chars ">").length = 1 from rfl, show (chars "</").length = 2 from rfl, show longest = 536870888 from rfl] at short
    -- the two calls give the texts of the parts
    obtain ⟨c, hc, uc⟩ := prints child (n := n) (room := room - 1) (i := 1) (by omega) (by omega) (by omega) (by rw [show longest = 536870888 from rfl]; omega)
    obtain ⟨m, hm, um⟩ := prints next (n := n) (room := room - 1) (i := 1) (by omega) (by omega) (by omega) (by rw [show longest = 536870888 from rfl]; omega)
    have fits : caseOf render.cases [(Tree.element tag child next).data] = some ([.val (.str tag), child.data, next.data], element) := by
      have tag_ : tag.length ≤ longest := by rw [length_eq, show longest = 536870888 from rfl]; omega
      simp only [Tree.data, render, forms, List.zip_cons_cons, caseOf, allParts, Form.parts, partsOf, ite_eq_left tag_, ite_true]; rfl
    rw [one_call hi (by omega) fits]
    -- no String is too long on the way
    have h₀ := long_at (env := [.val (.str tag), child.data, next.data]) (i := 0) rfl
    unfold element
    rw [whenLess_run h₀ (by omega), whenLess_run h₀ (by omega), call_run rfl hc]
    have h₀ := long_at (env := [.val (.str tag), child.data, next.data, .val (.str c)]) (i := 0) rfl
    have h₃ := long_at (env := [.val (.str tag), child.data, next.data, .val (.str c)]) (i := 3) rfl
    show ∃ s : Text, Prog.run _ _ _ _ _ [.val (.str tag), child.data, next.data, .val (.str c)] = _ ∧ _
    rw [whenLess_run (plus_at h₀ h₃) (by rw [uc]; omega), whenLess_run (plus_at h₀ h₃) (by rw [uc]; omega), whenLess_run (plus_at h₀ (plus_at h₀ h₃)) (by rw [uc]; omega),
      whenLess_run (plus_at h₀ (plus_at h₀ h₃)) (by rw [uc]; omega), call_run rfl hm]
    have h₀ := long_at (env := [.val (.str tag), child.data, next.data, .val (.str c), .val (.str m)]) (i := 0) rfl
    have h₃ := long_at (env := [.val (.str tag), child.data, next.data, .val (.str c), .val (.str m)]) (i := 3) rfl
    have h₄ := long_at (env := [.val (.str tag), child.data, next.data, .val (.str c), .val (.str m)]) (i := 4) rfl
    show ∃ s : Text, Prog.run _ _ _ _ _ [.val (.str tag), child.data, next.data, .val (.str c), .val (.str m)] = _ ∧ _
    rw [whenLess_run (plus_at h₀ (plus_at h₃ (plus_at h₀ h₄))) (by rw [uc, um]; omega)]
    -- and the texts stand one after the other
    let ss : List Text := [.ofUnits (chars "<"), tag, .ofUnits (chars ">"), c, .ofUnits (chars "</"), tag, .ofUnits (chars ">"), m]
    refine ⟨Prim.concatAll (M := Js) 64 ss, rfl, (concat_units (ss := ss)).trans ?_⟩
    have a : (Text.ofUnits (chars "<")).units = chars "<" := rfl
    have b : (Text.ofUnits (chars ">")).units = chars ">" := rfl
    have d : (Text.ofUnits (chars "</")).units = chars "</" := rfl
    simp only [ss, List.flatMap_cons, List.flatMap_nil, List.append_nil, a, b, d, uc, um, Tree.html, List.append_assoc]

/-! ## Both together -/

/-- What `checked` says of the loaded script. -/
theorem found_spec {P : Machine.Program} {out : List Part} (h : found P = some out) : ∃ f c G O, load P = some (f, c) ∧ G.store = c.store ∧ prototypes c = some O ∧
    (∀ q ∈ pieces P G O f c, checkPiece (world P G O c) (pieces P G O f c) q = true) ∧ (f : Nat) < G.store.size ∧ (∀ r ∈ c.context, (r : Nat) < G.store.size) ∧ small (pieces P G O f c) = some out := by
  unfold found at h
  split at h
  case h_2 => cases h
  next f c hl =>
  split at h
  case h_2 => cases h
  next G O hG ho =>
  split at h
  case h_2 => cases h
  next good =>
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at good
  refine ⟨f, c, G, O, hl, ?_, ho, good.1.1, good.1.2, good.2, h⟩
  unfold Ground.of at hG
  split at hG
  · cases hG; rfl
  · cases hG

/-- The first piece is a call from outside. -/
theorem first_piece {P : Machine.Program} {G : Ground} {O : Protos} {f : Ref} {c : Config Js host} {out : List Part} (h : small (pieces P G O f c) = some out) (ne : out ≠ []) :
    ∃ q : Piece, (pieces P G O f c)[0]? = some (q.calling (world P G O c) f c.context 1) := by
  unfold pieces at h ⊢
  dsimp only at h ⊢
  split at h
  · next q ps hs => exact ⟨q, rfl⟩
  · cases h; exact absurd rfl ne

instance : AnswersFilled answers := inferInstanceAs (AnswersFilled fun _ _ _ => none)
instance : AnswersGrow answers := inferInstanceAs (AnswersGrow fun _ _ _ => none)

/-- spec 031 FR10, FR11: for every tree, a call of the script's function returns the tree's text as HTML.

The script was loaded in a new realm, and its function is at `f`. Then the run has gone on to any store that still has all of that as it was. Whoever calls the function does so from the context of
the realm, with one argument, a value that stands for the tree: *null*, a String, or an object with the properties `tag`, `child` and `next`, each with a value that stands for the part. Parts of the
tree can be one object. The call changes nothing that was there, whatever the host is.

There has to be room: the text can't be longer than V8's longest String, and the calls in each other, with the contexts that are there, not more than the 10,000 that the model has. A real engine has
less room than that, and throws a RangeError sooner. -/
theorem render_right {f : Ref} {c : Config Js host} (loaded : load standard = some (f, c)) {O : Protos} (ho : prototypes c = some O) (t : Tree) (short : t.html.length ≤ longest) {more : List Ref}
    (deep : t.depth + 3 + more.length < 10000) {τ : Store} (later : Grows c.store τ) {l : Ref} {e : Cell} {w : LanguageValue sorts} (hl : c.store.size ≤ (l : Nat)) (he : τ.cell? l = some e)
    (is : IsList e [w.val]) (stands : Stands .same O (beside c.store.size l τ) w.val t.data) (H : HostOps Js) :
    Returns (p := .v8) (answers := answers) standard.plain H (c.context ++ more) c.agent τ f l fun u τ' => Grows τ τ' ∧ ∃ s : Text, u = .str s ∧ s.units = t.html := by
  obtain ⟨f', c', G, O', hl', store, ho', good, hf, hcx, hsmall⟩ := found_spec checked
  cases loaded.symm.trans hl'
  cases ho.symm.trans ho'
  obtain ⟨q, first⟩ := first_piece hsmall nofun
  obtain ⟨s, hs, units⟩ := prints t (n := t.depth) (room := t.depth + 3) (i := 0) (by omega) (Nat.le_refl _) (Nat.le_refl _) short
  rw [← store] at later hl stands
  have right := call_right (p := .v8) (answers := answers) (W := world standard G O c) (τ := τ) (more := more) (ds := [t.data]) (args := [w]) (fun _ h => by cases h) (isPlain_plain standard) good hsmall first
    (known := nothingKnown) (fun h => by cases h) hs later hf hcx hl he is rfl
    (fun i w' d hw hd => by
      cases i with
      | succ i => cases hw
      | zero => cases hw; cases hd; exact stands) deep H
  intro to a pc L dst below hq
  obtain ⟨u, τ', k, ⟨grows, is_⟩, goes⟩ := right to a pc L dst below hq
  exact ⟨u, τ', k, ⟨grows, s, by cases is_; rfl, units⟩, goes⟩

/-! ### There is such a call for every tree

The theorem would say nothing if no store had a value that stands for the tree. So here one is made, for every tree. -/

/-- Puts a tree into a store: its value, and the store with its objects. -/
def Tree.put (O : Protos) : Tree → Store → LanguageValue sorts × Store
  | .nothing, σ => (⟨.null, rfl⟩, σ)
  | .text t, σ => (⟨.str t, rfl⟩, σ)
  | .element tag child next, σ =>
    let (a, σ) := child.put O σ
    let (b, σ) := next.put O σ
    (⟨.obj (σ.size + 1), rfl⟩, grown σ [listCell.cell, objectCell (objectFields O.object σ.size) (named [(str "tag", ⟨.str tag, rfl⟩), (str "child", a), (str "next", b)])])

theorem grown_grows (σ : Store) (cs : List Cell) : Grows σ (grown σ cs) :=
  ⟨by rw [grown_size]; exact Nat.le_add_right _ _, fun r hr => by rw [grown_cell, ite_eq_left hr]⟩

theorem put_grows (O : Protos) : ∀ (t : Tree) (σ : Store), Grows σ (t.put O σ).2
  | .nothing, σ | .text _, σ => .refl σ
  | .element _ child next, σ => ((put_grows O child σ).trans (put_grows O next _)).trans (grown_grows _ _)

/-- The value that was put there stands for the tree, in that store and in every later one. -/
theorem put_stands (O : Protos) {τ : Store} {m l : Nat} : ∀ (t : Tree) (σ : Store), m ≤ σ.size → Grows (t.put O σ).2 τ → (t.put O σ).2.size ≤ l → Stands .same O (beside m l τ) (t.put O σ).1.val t.data
  | .nothing, _, _, _, _ => .val .null
  | .text t, _, _, _, _ => .val (.str t)
  | .element tag child next, σ, hm, hg, hl => by
    let σ₁ := (child.put O σ).2
    let σ₂ := (next.put O σ₁).2
    let cells := [listCell.cell, objectCell (objectFields O.object σ₂.size) (named [(str "tag", ⟨.str tag, rfl⟩), (str "child", (child.put O σ).1), (str "next", (next.put O σ₁).1)])]
    have hg : Grows (grown σ₂ cells) τ := hg
    have hl : (grown σ₂ cells).size ≤ l := hl
    have size : (grown σ₂ cells).size = σ₂.size + 2 := grown_size _ _
    have g₁ : Grows σ σ₁ := put_grows O child σ
    have g₂ : Grows σ₁ σ₂ := put_grows O next σ₁
    have g₃ : Grows σ₂ τ := (grown_grows _ _).trans hg
    have big : m ≤ σ₂.size := Nat.le_trans hm (g₁.trans g₂).size
    have at_ (j : Nat) (hj : j < 2) : beside m l τ (σ₂.size + j) = cells[j]? := by
      rw [show beside m l τ (σ₂.size + j) = τ.cell? (σ₂.size + j) from ite_eq_right (by omega), hg.same _ (by omega), grown_cell, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    refine .object (ws := [⟨.str tag, rfl⟩, (child.put O σ).1, (next.put O σ₁).1]) (at_ 1 (by omega)) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (at_ 0 (by omega)) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl fun i s d w hp hw => ?_
    have l₂ : σ₂.size ≤ l := by omega
    have l₁ : σ₁.size ≤ l := Nat.le_trans g₂.size l₂
    match i with
    | 0 => cases hp; cases hw; exact .val (.str tag)
    | 1 => cases hp; cases hw; exact put_stands O child σ hm (g₂.trans g₃) l₁
    | 2 => cases hp; cases hw; exact put_stands O next σ₁ (Nat.le_trans hm g₁.size) g₃ l₂
    | i + 3 => cases hp

/-- spec 031 FR10: the script is loaded, a tree is put into the store, whichever it is, and the function is called with it. That returns the tree's text as HTML. -/
theorem render_prints (t : Tree) (short : t.html.length ≤ longest) (deep : t.depth + 3 < 10000) : ∃ (f : Ref) (c : Config Js host) (O : Protos), load standard = some (f, c) ∧ prototypes c = some O ∧
    ∀ H : HostOps Js, Returns (p := .v8) (answers := answers) standard.plain H c.context c.agent (grown (t.put O c.store).2 [{ listCell.cell with last := #[(t.put O c.store).1.val] }]) f (t.put O c.store).2.size
      fun u _ => ∃ s : Text, u = .str s ∧ s.units = t.html := by
  obtain ⟨f, c, G, O, loaded, -, ho, -⟩ := found_spec checked
  refine ⟨f, c, O, loaded, ho, fun H => ?_⟩
  have grows := put_grows O t c.store
  let args : Cell := { listCell.cell with last := #[(t.put O c.store).1.val] }
  have here : (grown (t.put O c.store).2 [args]).cell? (t.put O c.store).2.size = some args := by rw [grown_cell, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self]; rfl
  have right := render_right loaded ho t short (more := []) (by simpa using deep) (grows.trans (grown_grows _ _)) grows.size here ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (put_stands O t c.store (Nat.le_refl _) (grown_grows _ _) (Nat.le_refl _)) H
  rw [List.append_nil] at right
  intro to a pc L dst below hq
  obtain ⟨u, τ', k, ⟨_, h⟩, goes⟩ := right to a pc L dst below hq
  exact ⟨u, τ', k, h, goes⟩

end Example.Recursion
