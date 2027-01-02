import ReactFiles.Jsx

/-!
# What the theorem about React's `jsx` says, and what it refuses

`ReactFiles.Jsx.jsx_right` is about every type and all values. Here it is for one element, `<p>Hello</p>`. And here is React's file with a small mistake in it, each time another one: then the
check finds another program than the one of the theorem.
-/

namespace ReactFiles.Jsx.Examples

open Facts.Pieces Facts.Pieces.Loaded

/-! ## One element -/

def hello : Data := .object [(str "children", .val (.str (str "Hello")))]

/-- `jsx("p", { children: "Hello" })` returns this object, in every run in which React's file was loaded. -/
theorem paragraph : CallsGive "jsx" [.val (.str (str "p")), hello]
    (.object [(str "$$typeof", .val (.sym element)), (str "type", .val (.str (str "p"))), (str "key", .val .null), (str "ref", .val .null), (str "props", hello)]) := by
  have named : Named ["children"] [(str "children", .val (.str (str "Hello")))] := rfl
  obtain ⟨r, is, calls⟩ := jsx_right (type := .val (.str (str "p"))) ⟨_, by decide, named⟩
  rw [jsx_plain named (by decide +kernel) (by decide +kernel) _ [] (key := .val .null) (by rfl)] at is
  cases is; exact @calls

/-! ## React's file with a mistake in it -/

def one : List (List String) := [["className", "children"]]

/-- Whether the search finds in a script what the theorem says of React's file, for two properties. -/
def isReacts (script : String) : Bool :=
  report script "jsx" [{ name := "jsxProd", forms := one.map (formsOf []), height := 6 }] 2 == showCode [{ height := 6, cases := casesOf [] (fun _ => .const .null) one }]

def changed (a b : String) : String := ReactFiles.Jsx.script.replace a b

#guard isReacts ReactFiles.Jsx.script
-- a key where there is none
#guard !isReacts (changed "var key = null;" "var key = \"\";")
-- no `ref` is *undefined*, and not *null*
#guard !isReacts (changed "void 0 !== config ? config : null" "config")
-- properties that get lost
#guard !isReacts (changed "props: maybeKey" "props: {}")
-- the same properties in another order
#guard !isReacts (changed "type: type,\n    key: key," "key: key,\n    type: type,")
-- a property of its own for each element
#guard !isReacts (changed "config = maybeKey.ref;" "config = maybeKey.ref; maybeKey.seen = true;")
-- All of these changes are changes.
#guard [("var key = null;", 1), ("void 0 !== config ? config : null", 1), ("props: maybeKey", 1), ("type: type,\n    key: key,", 1), ("config = maybeKey.ref;", 1)].all fun (a, n) =>
  (ReactFiles.Jsx.script.splitOn a).length == n + 1

/-! ## The Symbols of the description -/

/-- The description of a Symbol in the store of the loaded file. -/
def description (r : Ecma.Ref) : Option String := do
  let (_, c) ← load standard ReactFiles.Jsx.script "jsx"
  let e ← c.store.cell? r
  let (_, .str s) ← e.fields.find? fun f => Nat.beq f.1 n%"Description" | none
  return Facts.Source.toText s.units

#guard description loaded.element == some "react.transitional.element"
#guard description loaded.fragment == some "react.fragment"

end ReactFiles.Jsx.Examples
