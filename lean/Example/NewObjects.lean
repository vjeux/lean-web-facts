import Example.Recursion

/-!
# Functions that make objects, for every tree

`wrap` makes a new tree out of a tree, in which each text is in an element of its own. `page` puts that into an object that it makes itself, and has `render` print it. So one function returns objects
that it has made, and another one is given an object that its caller has made (spec 031 FR10, DEC-5).

`page_prints` says what `page` returns for every tree. Before that, `wraps` says that `wrap` gives the tree `wrapped t`. The kernel alone checks all of it, as in `lean/Example/Recursion.lean`.
-/

namespace Example.NewObjects

open Ecma Ecma.Machine EcmaEngine Facts Facts.Exact Facts.Pieces Facts.Pieces.Loaded Facts.Json
open Example.Recursion (Tree nothing text object render one_call text_fits length_eq prints)

def script : String := "function wrap(node) {
  if (node === null) return null;
  if (typeof node === \"string\") return { tag: \"b\", child: node, next: null };
  return { tag: node.tag, child: wrap(node.child), next: wrap(node.next) };
}
function render(node) {
  if (node === null) return \"\";
  if (typeof node === \"string\") return node;
  return \"<\" + node.tag + \">\" + render(node.child) + \"</\" + node.tag + \">\" + render(node.next);
}
function page(node) {
  return render({ tag: \"main\", child: wrap(node), next: null });
}"

/-- What `wrap` makes of a tree. -/
def wrapped : Tree → Tree
  | .nothing => .nothing
  | .text t => .element (str "b") (.text t) .nothing
  | .element tag child next => .element tag (wrapped child) (wrapped next)

/-- What `page` prints. -/
def whole (t : Tree) : Tree := .element (str "main") (wrapped t) .nothing

/-! ## What the functions do, as a small program -/

/-- A new object with the names of a node. -/
def node (tag child next : Arg) : Arg := .object [(str "tag", tag), (str "child", child), (str "next", next)]
def null : Arg := .const .null

/-- A call of `wrap`. It calls itself for two parts, and what these calls return is at the places 3 and 4. `self` is the number of the piece that it is. -/
def wrap (self : Nat) : Part where
  height := 4
  cases := .case [nothing] (.give [null]) <| .case [text] (.give [node (.atom (.text (chars "b"))) (.atom (.at 0)) null]) <| .case [object]
    (.call self [.atom (.at 1)] 1 <| .case [.any] (.call self [.atom (.at 2)] 1 <| .case [.any] (.give [node (.atom (.at 0)) (.atom (.at 3)) (.atom (.at 4))]) .none) .none) .none

/-- A call of `page`. -/
def page : Part where
  height := 4
  cases := .case [.any] (.call 1 [.atom (.at 0)] 1 <| .case [.any] (.call 2 [node (.atom (.text (chars "main"))) (.atom (.at 1)) null] 1 <| .case [text] (.give [.atom (.at 2)]) .none) .none) .none

/-- The functions call each other from different places. So there is a piece for the first call, and one for the calls inside. -/
def code : List Part := [page, wrap 3, render 4, wrap 3, render 4]

/-- What the search is told. -/
def told : List Told := [{ name := "page", forms := [[.any]], results := [text] }, { name := "wrap", forms := [[nothing], [text], [object]] },
  { name := "render", forms := [[nothing], [text], [object]], results := [text] }]

/-! ## The machine does that -/

literal_program Steps := lower Ecma.Gen.Es2026.program parser for used script "page" [[(Tree.element (str "b") .nothing (.text (str "text"))).data]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The kernel has run the script and its functions, and has found that they do what the small program says. -/
theorem checked : found standard script "page" told 1 = some code := by
  rw [standard, Steps.eq_lower]
  kernel_computes

/-! ## The small program makes that tree, and prints it -/

/-- spec 031 DEC-3: for every tree for which there is room, the small program makes the tree with an element around each text. -/
theorem wraps : ∀ (t : Tree) {n room i : Nat}, code[i]? = some (wrap 3) → t.depth ≤ n → t.depth + 3 ≤ room → (wrapped t).html.length ≤ longest →
    runs .v8 answers nothingKnown code n i room [t.data] = some [(wrapped t).data]
  | t, 0, _, _, _, hn, _, _ => by cases t <;> simp only [Tree.depth] at hn <;> omega
  | .nothing, n + 1, room, i, hi, _, hr, _ => by
    rw [one_call hi (by simp only [Tree.depth] at hr; show 4 ≤ room; omega)]; rfl
  | .text t, n + 1, room, i, hi, _, hr, short => by
    have short : t.units.length ≤ longest := by
      simp only [wrapped, Tree.html, List.length_append] at short; omega
    rw [one_call hi (by simp only [Tree.depth] at hr; show 4 ≤ room; omega)]
    show Cases.run _ _ _ _ (.case [text] _ _) _ _ = _
    simp only [Cases.run, Tree.data, text_fits short]; rfl
  | .element tag child next, n + 1, room, i, hi, hn, hr, short => by
    simp only [Tree.depth] at hn hr
    simp only [wrapped, Tree.html, List.length_append] at short
    have hc := wraps child (n := n) (room := room - 1) (i := 3) rfl (by omega) (by omega) (by omega)
    have hm := wraps next (n := n) (room := room - 1) (i := 3) rfl (by omega) (by omega) (by omega)
    have fits : allParts [object] [(Tree.element tag child next).data] = some [.val (.str tag), child.data, next.data] := by
      have tag_ : tag.length ≤ longest := by rw [length_eq]; omega
      simp only [Tree.data, object, allParts, Form.parts, partsOf, ite_eq_left tag_, ite_true]; rfl
    have any (d : Data) : allParts [.any] [d] = some [d] := by cases d <;> rfl
    rw [one_call hi (by show 4 ≤ room; omega)]
    show Cases.run _ _ _ _ (.case [object] _ _) _ _ = _
    simp only [Cases.run, fits, List.nil_append, Prog.run, argsData, Arg.data, List.getElem?_cons_succ, List.getElem?_cons_zero, hc, hm, any, List.cons_append, node, argParts]
    rfl

theorem wrapped_depth : ∀ t : Tree, (wrapped t).depth ≤ t.depth + 1
  | .nothing => by simp only [wrapped, Tree.depth]; omega
  | .text _ => by simp only [wrapped, Tree.depth]; omega
  | .element _ child next => by
    have := wrapped_depth child
    have := wrapped_depth next
    simp only [wrapped, Tree.depth]; omega

/-- So `page` prints that tree in its own element. -/
theorem pages (t : Tree) (short : (whole t).html.length ≤ longest) :
    ∃ s : Text, runs .v8 answers nothingKnown code (t.depth + 3) 0 (t.depth + 6) [t.data] = some [.val (.str s)] ∧ s.units = (whole t).html := by
  have deep := wrapped_depth t
  have hw := wraps t (n := t.depth + 2) (room := t.depth + 5) (i := 1) rfl (by omega) (by omega) (by simp only [whole, Tree.html, List.length_append] at short; omega)
  obtain ⟨s, hs, units⟩ := prints (code := code) (self := 4) rfl (whole t) (n := t.depth + 2) (room := t.depth + 5) (i := 2) rfl
    (by simp only [whole, Tree.depth]; omega) (by simp only [whole, Tree.depth]; omega) short
  refine ⟨s, ?_, units⟩
  have any (d : Data) : allParts [.any] [d] = some [d] := by cases d <;> rfl
  rw [one_call (part := page) rfl (by show 4 ≤ t.depth + 6; omega)]
  show Cases.run _ _ _ _ (.case [.any] _ _) _ _ = _
  have hs : runs .v8 answers nothingKnown code (t.depth + 2) 2 (t.depth + 6 - 1) [.object [(str "tag", .val (.str (.ofUnits (chars "main")))), (str "child", (wrapped t).data), (str "next", .val .null)]] =
    some [.val (.str s)] := hs
  have hw : runs .v8 answers nothingKnown code (t.depth + 2) 1 (t.depth + 6 - 1) [t.data] = some [(wrapped t).data] := hw
  simp only [Cases.run, any, List.nil_append, Prog.run, argsData, Arg.data, List.getElem?_cons_zero, List.getElem?_cons_succ, hw, List.cons_append, node, null, argParts, atomIn, Option.map_some, hs,
    text_fits (show s.units.length ≤ longest by rw [units]; exact short)]

/-! ## Both together -/

/-- spec 031 FR10, DEC-5: for every tree, a call of `page` returns the text of the tree that `wrap` makes of it, in an element `main`. All objects of that tree are new. -/
theorem page_prints (t : Tree) (short : (whole t).html.length ≤ longest) (deep : t.depth + 6 < 10000) :
    ∃ s : Text, s.units = (whole t).html ∧ CallGives script "page" [t.data] (.val (.str s)) := by
  obtain ⟨s, hs, units⟩ := pages t short
  exact ⟨s, units, call_put checked hs deep rfl (by simp only [allOfLanguage, Example.Recursion.real t]; rfl)⟩

end Example.NewObjects
