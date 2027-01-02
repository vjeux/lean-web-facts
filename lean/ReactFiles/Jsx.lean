import Ecma.Meta.Decide
import Facts.SmallText
import Facts.Walking
import ReactDom.Elements

/-!
# React's own `jsx`

`react-jsx-runtime.production.js` of React 19.3.1 is loaded here as npm has it. `jsx_right` says what its function `jsx` returns, in every run of ES2026: the element that `Elements.jsx` describes, for
every type and all values of the properties. So far that's for properties with some of four names, in one order, and with a String or nothing as the key (spec 031 FR8).

There are two halves. `checked` has the kernel load the file, run the function once for each set of names with unknowns for the values, and compare that with a small program. And `code_jsx` says that
this program gives what `Elements.jsx` says, for all values. That has no JavaScript in it.
-/

namespace ReactFiles.Jsx

open ReactDom
open Ecma Ecma.Machine EcmaEngine Facts Facts.Exact Facts.Pieces Facts.Pieces.Loaded Facts.Json

/-- React's file, with SHA-256 1e46f15002696985e80c61d47aaa30dabb03c954270a690f5f7dfbbacfa9002b. -/
def file : String := include_str "../../tests/react/react-jsx-runtime.production.js"

/-- The file as Node loads a module: in a function that gets `exports` and `module`. Then the page has `jsx` and `jsxs`. -/
def script : String :=
  "var module = { exports: {} };\n(function (exports, require, module, __filename, __dirname) {" ++ file ++ "\n}).call(module.exports, module.exports, undefined, module);\nvar jsx = module.exports.jsx, jsxs = module.exports.jsxs;\n"

/-- All lists that have some of these, in this order. -/
def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: as => (sublists as).flatMap fun l => [a :: l, l]

/-- The names of the properties that are spoken of: any of these four, in this order. -/
def sets : List (List String) := sublists ["className", "id", "onClick", "children"]

/-- The forms of what `jsx` gets: a type, its properties, and maybe a key. -/
def formsOf (key : List Pieces.Form) (names : List String) : List Pieces.Form := .any :: .object (names.map fun s => (str s, .any)) :: key

def told (key : List Pieces.Form) : List Told := [{ name := "jsxProd", forms := sets.map (formsOf key), height := 6 }]

/-- `Symbol.for("react.transitional.element")` -/
def element : Ref := 1695

/-- An element with the type at the place 0, and with its properties at the places from 1 on. -/
def made (key : Nat → Arg) (names : List String) : Arg := .object [(str "$$typeof", .const (.sym element)), (str "type", .atom (.at 0)), (str "key", key (names.length + 1)),
  (str "ref", .const .null), (str "props", .object (names.zipIdx.map fun (s, i) => (str s, .atom (.at (i + 1)))))]

def casesOf (forms : List Pieces.Form) (key : Nat → Arg) : List (List String) → Cases
  | [] => .none
  | names :: more => .case (formsOf forms names) (.give [made key names]) (casesOf forms key more)

/-- What `jsx` does: without a key, and with a String as its key. -/
def code : List Part := [{ height := 6, cases := casesOf [] (fun _ => .const .null) sets }]
def codeWithKey : List Part := [{ height := 6, cases := casesOf [.text longest] (fun i => .atom (.at i)) sets }]

/-- What the description knows of this script. -/
def loaded : Elements.Loaded := { element, fragment := 1706, isFunction := fun _ => false, hasDefaults := fun _ => false, isContext := fun _ => false }

/-- Properties with these names, in this order. -/
def Named (names : List String) (ps : List (Text × Data)) : Prop := ps.map (·.1) = names.map str

theorem parts_any : ∀ {names : List String} {ps : List (Text × Data)}, Named names ps → partsOf (names.map fun s => (str s, .any)) ps = some (ps.map (·.2))
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | s :: names, (t, d) :: ps, h => by
    obtain ⟨h₁, h₂⟩ := List.cons.inj h
    have h₁ : t = str s := h₁
    subst h₁
    have any : Form.any.parts d = some [d] := by cases d <;> rfl
    have rest := parts_any (names := names) (ps := ps) h₂
    simp only [List.map_cons, partsOf, ite_true, any, rest]; rfl

theorem parts_other : ∀ {names : List String} {ps : List (Text × Data)}, ¬ Named names ps → partsOf (names.map fun s => (str s, .any)) ps = none
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | s :: names, (t, d) :: ps, h => by
    simp only [List.map_cons, partsOf]
    split
    · next e =>
      have h' : ¬ Named names ps := fun e' => h (by unfold Named at e' ⊢; rw [List.map_cons, List.map_cons, e', e])
      rw [parts_other h']; cases Form.any.parts d <;> rfl
    · rfl


/-! ## What the small program gives -/

/-- The unknown places of an element's properties are at their places. -/
theorem parts_at {env : List Data} : ∀ {names : List String} {ps : List (Text × Data)} {k : Nat}, Named names ps → (∀ (i : Nat) (p : Text × Data), ps[i]? = some p → env[k + i + 1]? = some p.2) →
    argParts .v8 answers env ((names.zipIdx k).map fun (s, i) => (str s, .atom (.at (i + 1)))) = some ps
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | s :: names, (t, d) :: ps, k, h, at_ => by
    obtain ⟨h₁, h₂⟩ := List.cons.inj h
    have h₁ : t = str s := h₁
    subst h₁
    have rest := parts_at (names := names) (ps := ps) (k := k + 1) h₂ fun i p hp => by rw [show k + 1 + i + 1 = k + (i + 1) + 1 by omega]; exact at_ (i + 1) p hp
    have here : env[k + 1]? = some d := at_ 0 _ rfl
    simp only [List.zipIdx_cons, List.map_cons, argParts, Arg.data, here, rest]

/-- The element that the small program gives. -/
theorem made_data {env : List Data} {names : List String} {ps : List (Text × Data)} {type key : Data} {keyAt : Nat → Arg} (h : Named names ps) (hk : (keyAt (names.length + 1)).data .v8 answers env = some key)
    (first : env[0]? = some type) (at_ : ∀ (i : Nat) (p : Text × Data), ps[i]? = some p → env[i + 1]? = some p.2) :
    (made keyAt names).data .v8 answers env = some (.object [(str "$$typeof", .val (.sym element)), (str "type", type), (str "key", key), (str "ref", .val .null), (str "props", .object ps)]) := by
  have props := parts_at (k := 0) (env := env) h fun i p hp => by rw [Nat.zero_add]; exact at_ i p hp
  simp only [made, Arg.data, argParts, first, hk, props]

/-- The names that the description has are those of the small program. -/
theorem names_same : Elements.named u%"$$typeof" = str "$$typeof" ∧ Elements.named u%"type" = str "type" ∧ Elements.named u%"key" = str "key" ∧ Elements.named u%"ref" = str "ref" ∧
    Elements.named u%"props" = str "props" := by decide +kernel

/-- What a name has that isn't among the properties. -/
theorem get_other {names : List String} {ps : List (Text × Data)} (h : Named names ps) {s : String} (no : (names.map str).all (· ≠ str s) = true) :
    Elements.get ps (str s) = .val .undefined ∧ Elements.has ps (str s) = false := by
  have none_ : ∀ p ∈ ps, p.1 ≠ str s := fun p hp => by
    have : p.1 ∈ names.map str := h ▸ List.mem_map_of_mem hp
    simpa using List.all_eq_true.1 no _ this
  constructor
  · unfold Elements.get
    rw [List.find?_eq_none.2 fun p hp => by simpa using none_ p hp]
  · unfold Elements.has
    exact List.any_eq_false.2 fun p hp => by simpa using none_ p hp

/-- What the description gives for properties without the names `key` and `ref`. -/
theorem jsx_plain {names : List String} {ps : List (Text × Data)} (h : Named names ps) (noKey : (names.map str).all (· ≠ str "key") = true) (noRef : (names.map str).all (· ≠ str "ref") = true)
    (type : Data) (more : List Data) {key : Data} (hk : Elements.keyOf ps (more.head?.getD (.val .undefined)) = some key) :
    Elements.jsx loaded (type :: .object ps :: more) =
      some (.object [(str "$$typeof", .val (.sym element)), (str "type", type), (str "key", key), (str "ref", .val .null), (str "props", .object ps)]) := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := names_same
  obtain ⟨-, has⟩ := get_other h noKey
  obtain ⟨ref, -⟩ := get_other h noRef
  have keeps : Elements.keepsProps ps = true := by unfold Elements.keepsProps; rw [n₃, has]; rfl
  simp only [Elements.jsx, hk, keeps, ite_true, Option.bind_eq_bind, Option.bind_some, Elements.elementOf, n₁, n₂, n₃, n₄, n₅, ref, Elements.isUndefined]
  rfl

/-- All sets of names are without `key` and `ref`. -/
theorem sets_plain : sets.all (fun names => (names.map str).all (· ≠ str "key") && (names.map str).all (· ≠ str "ref")) = true := by decide +kernel

/-- What the cases give for properties that have one of the sets of names. -/
theorem cases_run {forms : List Pieces.Form} {keyAt : Nat → Arg} {more : List Data} {key : Data} {call : Nat → Nat → List Data → Option (List Data)} {room : Nat} {type : Data} {ps : List (Text × Data)}
    (parts : allParts forms more = some more) (hk : ∀ names, Named names ps → (keyAt (names.length + 1)).data .v8 answers (type :: ps.map (·.2) ++ more) = some key) :
    ∀ {all : List (List String)}, (∃ names ∈ all, Named names ps) → (casesOf forms keyAt all).run .v8 answers call room [] (type :: .object ps :: more) =
      some [.object [(str "$$typeof", .val (.sym element)), (str "type", type), (str "key", key), (str "ref", .val .null), (str "props", .object ps)]]
  | [], h => by obtain ⟨_, h, _⟩ := h; cases h
  | names :: all, h => by
    by_cases here : Named names ps
    · have fits : allParts (formsOf forms names) (type :: .object ps :: more) = some (type :: ps.map (·.2) ++ more) := by
        simp only [formsOf, allParts, Form.parts, parts_any here, parts]; rfl
      have at_ (i : Nat) (p : Text × Data) (hp : ps[i]? = some p) : (type :: ps.map (·.2) ++ more)[i + 1]? = some p.2 := by
        have : i < ps.length := (List.getElem?_eq_some_iff.1 hp).1
        rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left (by rw [List.length_map]; exact this), List.getElem?_map, hp]; rfl
      simp only [casesOf, Cases.run, fits, List.nil_append, Prog.run, argsData, made_data here (hk names here) rfl at_]
    · have not_ : allParts (formsOf forms names) (type :: .object ps :: more) = none := by
        simp only [formsOf, allParts, Form.parts, parts_other here]
      have rest : ∃ names ∈ all, Named names ps := by
        obtain ⟨n, hn, h⟩ := h
        rcases List.mem_cons.1 hn with rfl | hn
        · exact absurd h here
        · exact ⟨n, hn, h⟩
      simp only [casesOf, Cases.run, not_]
      exact cases_run parts hk rest

/-- spec 031 DEC-3: without a key, for every type and every value of the properties, the small program gives the element of the description. -/
theorem code_jsx {type : Data} {ps : List (Text × Data)} (h : ∃ names ∈ sets, Named names ps) :
    ∃ r, runs .v8 answers nothingKnown code 1 0 6 [type, .object ps] = some [r] ∧ Elements.jsx loaded [type, .object ps] = some r := by
  obtain ⟨names, hn, named⟩ := h
  obtain ⟨noKey, noRef⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 sets_plain names hn)
  have key : Elements.keyOf ps (.val .undefined) = some (.val .null) := by
    have := (get_other named noKey).1
    rw [← names_same.2.2.1] at this
    simp only [Elements.keyOf, this, Elements.isUndefined]
  refine ⟨_, ?_, jsx_plain named noKey noRef type [] key⟩
  show Cases.run .v8 answers _ 6 (casesOf [] _ sets) [] [type, .object ps] = _
  exact cases_run (more := []) rfl (fun _ _ => rfl) ⟨names, hn, named⟩

/-- The same with a String as the key. -/
theorem code_jsx_key {type : Data} {ps : List (Text × Data)} {key : Text} (short : key.length ≤ longest) (h : ∃ names ∈ sets, Named names ps) :
    ∃ r, runs .v8 answers nothingKnown codeWithKey 1 0 6 [type, .object ps, .val (.str key)] = some [r] ∧ Elements.jsx loaded [type, .object ps, .val (.str key)] = some r := by
  obtain ⟨names, hn, named⟩ := h
  obtain ⟨noKey, noRef⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 sets_plain names hn)
  have key_ : Elements.keyOf ps (.val (.str key)) = some (.val (.str key)) := by
    have := (get_other named noKey).1
    rw [← names_same.2.2.1] at this
    simp only [Elements.keyOf, this, Elements.isUndefined, Elements.textOf]; rfl
  refine ⟨_, ?_, jsx_plain named noKey noRef type [.val (.str key)] key_⟩
  show Cases.run .v8 answers _ 6 (casesOf [.text longest] _ sets) [] [type, .object ps, .val (.str key)] = _
  refine cases_run (more := [.val (.str key)]) (by simp only [allParts, Form.parts, ite_eq_left short]; rfl) (fun names hn => ?_) ⟨names, hn, named⟩
  have size : ps.length = names.length := by simpa using congrArg List.length hn
  show (type :: ps.map (·.2) ++ [.val (.str key)])[names.length + 1]? = _
  rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_right (by rw [List.length_map, size]; exact Nat.le_refl _), List.length_map, size, Nat.sub_self]; rfl

/-! ## The machine does what the small program says -/

/-- Some data to call the function with. The kernel gets the algorithms that run then as literal code. -/
def sample : Data := .val (.str (str "a"))
def samples : List (List Data) := [[], ["children"]].flatMap fun names =>
  let ps : Data := .object (names.map fun s => (str s, sample))
  [[sample, ps], [sample, ps, sample]]

literal_program Steps := lower Ecma.Gen.Es2026.program parser for used script "jsx" samples

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The kernel has loaded React's file, and has found that its `jsx` does what `code` says. -/
theorem checked : found standard script "jsx" (told []) 2 = some code := by
  rw [found_walks, standard, Steps.eq_lower]
  kernel_computes

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The same with a String as the key. -/
theorem checked_key : found standard script "jsx" (told [.text longest]) 3 = some codeWithKey := by
  rw [found_walks, standard, Steps.eq_lower]
  kernel_computes

/-! ## React's own `jsx`, for every type and all values -/

/-- A call of a function of React's file, in a real run. The file was loaded in a new realm, and then the run has gone on to any store that still has all of it as it was. The function gets values
that stand for `ds`. Then it returns a value that stands for `r`, and nothing that was there has changed. -/
def CallsGive (name : String) (ds : List Data) (r : Data) : Prop :=
  ∀ {f : Ref} {c : Config Js host} {O : Protos}, load standard script name = some (f, c) → prototypes c = some O →
    ∀ {more : List Ref} {τ : Store} {l : Ref} {e : Cell} {args : List Lang}, more.length + 6 < 10000 → Grows c.store τ → args.length = ds.length → c.store.size ≤ (l : Nat) → τ.cell? l = some e →
      IsList e (args.map (·.val)) → (∀ (i : Nat) (w : Lang) (d : Data), args[i]? = some w → ds[i]? = some d → Stands .same O (beside c.store.size l τ) w.val d) → ∀ H : HostOps Js,
        Returns (p := .v8) (answers := answers) standard.plain H (c.context ++ more) c.agent τ f l fun u τ' => Grows τ τ' ∧ Stands .same O (beside c.store.size l τ') u r

/-- spec 031 FR8: what React's `jsx` returns. Its properties have some of the names `className`, `id`, `onClick` and `children`, in this order, with any values, and the type is any value. Then a call
without a key returns the element that `Elements.jsx` describes. -/
theorem jsx_right {type : Data} {ps : List (Text × Data)} (h : ∃ names ∈ sets, Named names ps) : ∃ r, Elements.jsx loaded [type, .object ps] = some r ∧ CallsGive "jsx" [type, .object ps] r := by
  obtain ⟨r, gives, is⟩ := code_jsx (type := type) h
  exact ⟨r, is, fun loaded_ ho _ _ _ _ _ deep later size hl he list stands H => call_loaded checked loaded_ ho gives (by omega) later size size.symm hl he list stands H⟩

/-- The same with a String as the key. -/
theorem jsx_key_right {type : Data} {ps : List (Text × Data)} {key : Text} (short : key.length ≤ longest) (h : ∃ names ∈ sets, Named names ps) :
    ∃ r, Elements.jsx loaded [type, .object ps, .val (.str key)] = some r ∧ CallsGive "jsx" [type, .object ps, .val (.str key)] r := by
  obtain ⟨r, gives, is⟩ := code_jsx_key (type := type) short h
  exact ⟨r, is, fun loaded_ ho _ _ _ _ _ deep later size hl he list stands H => call_loaded checked_key loaded_ ho gives (by omega) later size size.symm hl he list stands H⟩

/-- And there is such a call, for all data that can be in a store. -/
theorem jsx_returns {type : Data} {ps : List (Text × Data)} (h : ∃ names ∈ sets, Named names ps) (real : allOfLanguage [type, .object ps] = true) :
    ∃ r, Elements.jsx loaded [type, .object ps] = some r ∧ CallGives script "jsx" [type, .object ps] r := by
  obtain ⟨r, gives, is⟩ := code_jsx (type := type) h
  exact ⟨r, is, call_put checked gives (by decide) rfl real⟩

end ReactFiles.Jsx
