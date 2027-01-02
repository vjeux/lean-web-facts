import Ecma.Meta.Decide
import Facts.Loaded

/-!
# A function that calls itself, for every tree

A script has a function that prints a tree, and calls itself for the parts. The last theorem, `render_prints`, says what a call of it returns, for every tree: its text as HTML. `render_right` says it
for any store in which such a call can happen.

The theorem speaks of the script's own text and of ES2026 as lean-web has it, in the engine of V8. There is nothing in it but Lean, and the kernel alone checks all of it (spec 031 FR10, DEC-3).
There are two halves:

1. `checked`: the kernel makes a realm, parses the script and runs it. Then it runs the function once for each form of its argument, with unknowns in the place of the parts, and compares what it does
   with a small program, `render`. Where the function calls itself, the run doesn't go into that call.
2. `prints`: that small program gives the tree's text. This is an induction over the tree, and knows no JavaScript.

That the two go together for a tree of any size is `Facts.Pieces.pieces_right`. What such a theorem has in common with others is in `Facts.Loaded`, and `lean/Example/NewObjects.lean` is one about
functions that make objects.
-/

namespace Example.Recursion

open Ecma Ecma.Machine EcmaEngine Facts Facts.Exact Facts.Pieces Facts.Pieces.Loaded Facts.Json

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

/-- Its text as HTML, in code units. -/
def Tree.html : Tree → List Nat
  | .nothing => []
  | .text t => t.units
  | .element tag child next => chars "<" ++ tag.units ++ chars ">" ++ child.html ++ chars "</" ++ tag.units ++ chars ">" ++ next.html

/-- How many calls of the function are in each other. -/
def Tree.depth : Tree → Nat
  | .nothing | .text _ => 1
  | .element _ child next => 1 + max child.depth next.depth

/-- A tree as the script gets it: *null*, a String, or an object with three properties. -/
def Tree.data : Tree → Data
  | .nothing => .val .null
  | .text t => .val (.str t)
  | .element tag child next => .object [(str "tag", .val (.str tag)), (str "child", child.data), (str "next", next.data)]

/-! ## What the function does, as a small program -/

/-- How long the text at a place is. -/
def long (i : Nat) : Atom := .app .length (.of [.at i])
def plus (a b : Atom) : Atom := .app .sum (.of [a, b])

/-- It goes on when a number is less than another one. Otherwise nothing is said: a String would be too long for the engine. -/
def whenLess (a : Atom) (n : Int) (rest : Prog) : Prog := .ask .less (.of [a, .int n]) rest .nothing

/-- The forms that a node can have. -/
def nothing : Pieces.Form := .exactly ⟨.null, rfl⟩
def text : Pieces.Form := .text longest
def object : Pieces.Form := .object [(str "tag", .text longest), (str "child", .any), (str "next", .any)]

/-- It calls itself for what is at a place, and gets a String. Nothing is said for any other result. `self` is the number of the piece that it is. -/
def again (self i : Nat) (rest : Prog) : Prog := .call self [.atom (.at i)] 1 (.case [text] rest .none)

/-- For an element. At the places 0, 1 and 2 are its tag, what is in it, and what comes behind it. At 3 and 4 is what the two calls give. -/
def element (self : Nat) : Prog :=
  whenLess (long 0) 536870888 <|
  whenLess (long 0) 536870887 <|
  again self 1 <|
  whenLess (plus (long 0) (long 3)) 536870887 <|
  whenLess (plus (long 0) (long 3)) 536870885 <|
  whenLess (plus (long 0) (plus (long 0) (long 3))) 536870885 <|
  whenLess (plus (long 0) (plus (long 0) (long 3))) 536870884 <|
  again self 2 <|
  whenLess (plus (long 0) (plus (long 3) (plus (long 0) (long 4)))) 536870884 <|
  .give [.atom (.app .concat (.of [.text (chars "<"), .at 0, .text (chars ">"), .at 3, .text (chars "</"), .at 0, .text (chars ">"), .at 4]))]


/-- A call of `render`. It has four execution contexts at most, without those of the calls in it. -/
def render (self : Nat) : Part where
  height := 4
  cases := .case [nothing] (.give [.atom (.text [])]) <| .case [text] (.give [.atom (.at 0)]) <| .case [object] (element self) .none

/-- The first call comes from outside, and the others from the function itself. They do the same. -/
def code : List Part := [render 1, render 1]

/-! ## The first half: the machine does that -/

literal_program Steps := lower Ecma.Gen.Es2026.program parser for used script "render" [[(Tree.element (str "b") .nothing (.text (str "text"))).data]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The kernel has run the script and its function, and has found that it does what `render` says. -/
theorem checked : found standard script "render" [{ name := "render", forms := [[nothing], [text], [object]], results := [text] }] 1 = some code := by
  rw [standard, Steps.eq_lower]
  kernel_computes

/-! ## The second half: the small program gives the tree's text -/

section
variable {env : List Data} {call : Nat → Nat → List Data → Option (List Data)} {room self : Nat}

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

theorem text_fits {s : Text} (short : s.units.length ≤ longest) : allParts [text] [.val (.str s)] = some [.val (.str s)] := by
  have short : s.length ≤ longest := by rw [length_eq]; exact short
  simp only [text, allParts, Form.parts, ite_eq_left short]; rfl

theorem again_run {j : Nat} {rest : Prog} {d : Data} {s : Text} (hj : env[j]? = some d) (hc : call self (room - 1) [d] = some [.val (.str s)]) (short : s.units.length ≤ longest) :
    (again self j rest).run .v8 answers call room env = rest.run .v8 answers call room (env ++ [.val (.str s)]) := by
  simp only [again, Prog.run, Cases.run, argsData, Arg.data, hj, hc, text_fits short]

/-- A call does what the small program says, when there is room. -/
theorem one_call {code : List Part} {part : Part} {n i : Nat} {ds : List Data} (hi : code[i]? = some part) (hr : part.height ≤ room) :
    runs .v8 answers nothingKnown code (n + 1) i room ds = part.cases.run .v8 answers (runs .v8 answers nothingKnown code n) room [] ds := by
  simp only [runs, nothingKnown, hi, Nat.ble_eq.mpr hr]

end

theorem concat_units {ss : List Text} : (Prim.concatAll (M := Js) 64 ss).units = ss.flatMap Text.units := EcmaEngine.StringCorrect.concatAll_units (M := Js) 64 ss

/-- spec 031 DEC-3: for every tree for which there is room, the small program gives its text as HTML. This is an induction over the tree, and knows no JavaScript. Other pieces can be there, too. -/
theorem prints {code : List Part} {self : Nat} (hs : code[self]? = some (render self)) : ∀ (t : Tree) {n room i : Nat}, code[i]? = some (render self) → t.depth ≤ n → t.depth + 3 ≤ room → t.html.length ≤ longest →
    ∃ s : Text, runs .v8 answers nothingKnown code n i room [t.data] = some [.val (.str s)] ∧ s.units = t.html
  | t, 0, _, _, _, hn, _, _ => by cases t <;> simp only [Tree.depth] at hn <;> omega
  | .nothing, n + 1, room, i, hi, _, hr, _ => by
    refine ⟨.ofUnits [], ?_, rfl⟩
    rw [one_call hi (by simp only [Tree.depth] at hr; show 4 ≤ room; omega)]; rfl
  | .text t, n + 1, room, i, hi, _, hr, short => by
    refine ⟨t, ?_, rfl⟩
    rw [one_call hi (by simp only [Tree.depth] at hr; show 4 ≤ room; omega)]
    show Cases.run _ _ _ _ (.case [text] _ _) _ _ = _
    simp only [Cases.run, Tree.data, text_fits short]; rfl
  | .element tag child next, n + 1, room, i, hi, hn, hr, short => by
    simp only [Tree.depth] at hn hr
    simp only [Tree.html, List.length_append] at short
    rw [show (chars "<").length = 1 from rfl, show (chars ">").length = 1 from rfl, show (chars "</").length = 2 from rfl, show longest = 536870888 from rfl] at short
    -- the two calls give the texts of the parts
    obtain ⟨c, hc, uc⟩ := prints hs child (n := n) (room := room - 1) hs (by omega) (by omega) (by rw [show longest = 536870888 from rfl]; omega)
    obtain ⟨m, hm, um⟩ := prints hs next (n := n) (room := room - 1) hs (by omega) (by omega) (by rw [show longest = 536870888 from rfl]; omega)
    have shortC : c.units.length ≤ longest := by rw [uc, show longest = 536870888 from rfl]; omega
    have shortM : m.units.length ≤ longest := by rw [um, show longest = 536870888 from rfl]; omega
    have fits : allParts [object] [(Tree.element tag child next).data] = some [.val (.str tag), child.data, next.data] := by
      have tag_ : tag.length ≤ longest := by rw [length_eq, show longest = 536870888 from rfl]; omega
      simp only [Tree.data, object, allParts, Form.parts, partsOf, ite_eq_left tag_, ite_true]; rfl
    rw [one_call hi (by show 4 ≤ room; omega)]
    show ∃ s : Text, Cases.run _ _ _ _ (.case [object] (element self) _) _ _ = _ ∧ _
    simp only [Cases.run, fits]
    rw [List.nil_append]
    -- no String is too long on the way
    have h₀ := long_at (env := [.val (.str tag), child.data, next.data]) (i := 0) rfl
    unfold element
    rw [whenLess_run h₀ (by omega), whenLess_run h₀ (by omega), again_run rfl hc shortC]
    have h₀ := long_at (env := [.val (.str tag), child.data, next.data, .val (.str c)]) (i := 0) rfl
    have h₃ := long_at (env := [.val (.str tag), child.data, next.data, .val (.str c)]) (i := 3) rfl
    show ∃ s : Text, Prog.run _ _ _ _ _ [.val (.str tag), child.data, next.data, .val (.str c)] = _ ∧ _
    rw [whenLess_run (plus_at h₀ h₃) (by rw [uc]; omega), whenLess_run (plus_at h₀ h₃) (by rw [uc]; omega), whenLess_run (plus_at h₀ (plus_at h₀ h₃)) (by rw [uc]; omega),
      whenLess_run (plus_at h₀ (plus_at h₀ h₃)) (by rw [uc]; omega), again_run rfl hm shortM]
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

/-- spec 031 FR10, FR11: for every tree, a call of the script's function returns the tree's text as HTML.

The script was loaded in a new realm, and its function is at `f`. Then the run has gone on to any store that still has all of that as it was. Whoever calls the function does so from the context of
the realm, with one argument, a value that stands for the tree: *null*, a String, or an object with the properties `tag`, `child` and `next`, each with a value that stands for the part. Parts of the
tree can be one object. The call changes nothing that was there, whatever the host is.

There has to be room: the text can't be longer than V8's longest String, and the calls in each other, with the contexts that are there, not more than the 10,000 that the model has. A real engine has
less room than that, and throws a RangeError sooner. -/
theorem render_right {f : Ref} {c : Config Js host} (loaded : load standard script "render" = some (f, c)) {O : Protos} (ho : prototypes c = some O) (t : Tree) (short : t.html.length ≤ longest)
    {more : List Ref} (deep : t.depth + 3 + more.length < 10000) {τ : Store} (later : Grows c.store τ) {l : Ref} {e : Cell} {w : LanguageValue sorts} (hl : c.store.size ≤ (l : Nat))
    (he : τ.cell? l = some e) (is : IsList e [w.val]) (stands : Pieces.Stands .same O (beside c.store.size l τ) w.val t.data) (H : HostOps Js) :
    Returns (p := .v8) (answers := answers) standard.plain H (c.context ++ more) c.agent τ f l fun u τ' => Grows τ τ' ∧ ∃ s : Text, u = .str s ∧ s.units = t.html := by
  obtain ⟨s, hs, units⟩ := prints (code := code) rfl t (n := t.depth) (room := t.depth + 3) (i := 0) rfl (Nat.le_refl _) (Nat.le_refl _) short
  have right := call_loaded checked loaded ho hs deep later (args := [w]) rfl rfl hl he is (fun i w' d hw hd => by
    cases i with
    | succ i => cases hw
    | zero => cases hw; cases hd; exact stands) H
  intro to a pc L dst below hq
  obtain ⟨u, τ', k, ⟨grows, is_⟩, goes⟩ := right to a pc L dst below hq
  exact ⟨u, τ', k, ⟨grows, s, by cases is_; rfl, units⟩, goes⟩

theorem real : ∀ t : Tree, isOfLanguage t.data = true
  | .nothing | .text _ => rfl
  | .element _ child next => by simp only [Tree.data, isOfLanguage, areOfLanguage, real child, real next]; rfl

/-- spec 031 FR10: the script is loaded, a tree is put into the store, whichever it is, and the function is called with it. That returns the tree's text as HTML. -/
theorem render_prints (t : Tree) (short : t.html.length ≤ longest) (deep : t.depth + 3 < 10000) : ∃ s : Text, s.units = t.html ∧ CallGives script "render" [t.data] (.val (.str s)) := by
  obtain ⟨s, hs, units⟩ := prints (code := code) rfl t (n := t.depth) (room := t.depth + 3) (i := 0) rfl (Nat.le_refl _) (Nat.le_refl _) short
  exact ⟨s, units, call_put checked hs deep rfl (by simp only [allOfLanguage, real t]; rfl)⟩

end Example.Recursion
