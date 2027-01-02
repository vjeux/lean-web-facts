import ReactDom.ElementsRight

/-!
# Elements that React makes

Some calls of `jsx`, `createElement` and `cloneElement`, with the element that the functions of `ReactDom.Elements` give. `theorem jsx_right` and its like say that it's this one. Beside them are wrong
versions of these functions, which give another element somewhere. So none of these theorems could be proved of them (spec 031 FR7).
-/

namespace Example.ReactElements

open ReactDom ReactDom.Elements EcmaEngine Facts.Pieces

/-- What is known of the script: its Symbols are at 0 and 1, and a function at 10. -/
def loaded : Loaded := { element := 0, fragment := 1, isFunction := (· == 10), hasDefaults := fun _ => false, isContext := fun _ => false }

def text (s : String) : Data := .val (.str (.ofUnits (s : Units)))
def number (n : Nat) : Data := .val (.num (.ofRat n))
def undefined : Data := .val .undefined
def null : Data := .val .null
def object (ps : List (String × Data)) : Data := .object (ps.map fun p => (.ofUnits (p.1 : Units), p.2))

mutual
/-- Data as a text that is easy to read: an element, which has five properties, is `<type key ref {properties}>`, and a key and a `ref` stand there only when they aren't *null*. -/
def said : Data → String
  | .val (.str s) => s!"'{Facts.Source.toText s.units}'"
  | .val (.num x) => Facts.Source.toText (numberText x)
  | .val (.bool b) => toString b
  | .val .undefined => "undefined"
  | .val .null => "null"
  | .list ds => "[" ++ ", ".intercalate (saidAll ds) ++ "]"
  | .object ps => match saidOf ps with
    | [_, (_, type), (_, key), (_, ref), (_, props)] =>
      let some_ (name d : String) := if d = "null" then "" else s!" {name}={d}"
      s!"<{type}{some_ "key" key}{some_ "ref" ref} {props}>"
    | ps => "{" ++ ", ".intercalate ((inOrder ps).map fun p => s!"{Facts.Source.toText p.1.units}: {p.2}") ++ "}"
  | _ => "?"
def saidAll : List Data → List String
  | [] => []
  | d :: ds => said d :: saidAll ds
def saidOf : List (Text × Data) → List (Text × String)
  | [] => []
  | (name, d) :: ps => (name, said d) :: saidOf ps
end

def made (d : Option Data) : String := (d.map said).getD "an error, or nothing is said"

def jsx (ps : List (String × Data)) (key : Data := undefined) : Option Data := Elements.jsx loaded [text "p", object ps, key]
def createElement (config : Data) (children : List Data := []) : Option Data := Elements.createElement loaded (text "p" :: config :: children)
/-- `cloneElement(<p …/>, config, ...children)` -/
def clone (ps : List (String × Data)) (config : Data) (children : List Data := []) : Option Data := do Elements.cloneElement loaded ((← jsx ps (text "k")) :: config :: children)

/-! ## `jsx` -/

#guard made (jsx [("id", text "a")]) = "<'p' {id: 'a'}>"
#guard made (jsx [("id", text "a")] (text "k")) = "<'p' key='k' {id: 'a'}>"
-- the key among the properties comes first, and isn't there any more
#guard made (jsx [("b", number 1), ("key", text "own"), ("1", number 2)] (text "k")) = "<'p' key='own' {1: 2, b: 1}>"
-- a key that is *undefined* is none, and one that is *null* is the text "null"
#guard made (jsx [("key", undefined)]) = "<'p' {}>"
#guard made (jsx [("key", null)]) = "<'p' key='null' {}>"
#guard made (jsx [("ref", number 1)]) = "<'p' ref=1 {ref: 1}>"
-- most calls have no third argument
#guard made (Elements.jsx loaded [text "p", object [("id", text "a")]]) = "<'p' {id: 'a'}>"

/-- Wrong: the key that is given comes first. -/
def givenFirst (ps : List (String × Data)) (key : Data) : Option Data := if isUndefined key then jsx ps else jsx (ps.filter (·.1 ≠ "key")) key
#guard made (givenFirst [("key", text "own")] (text "k")) ≠ made (jsx [("key", text "own")] (text "k"))
/-- Wrong: `key` stays among the properties. -/
def keepsKey (ps : List (String × Data)) : Option Data :=
  let ps := ps.map fun p => (Text.ofUnits (p.1 : Units), p.2)
  (keyOf ps undefined).map fun key => elementOf loaded (text "p") key ps
#guard made (keepsKey [("id", text "a")]) = made (jsx [("id", text "a")])
#guard made (keepsKey [("key", text "k")]) ≠ made (jsx [("key", text "k")])

/-! ## `createElement` -/

#guard made (createElement null) = "<'p' {}>"
#guard made (createElement (object [("key", text "k"), ("id", text "a"), ("__self", number 1)]) [text "x"]) = "<'p' key='k' {id: 'a', children: 'x'}>"
#guard made (createElement null [text "x", undefined]) = "<'p' {children: ['x', undefined]}>"
#guard made (createElement null [undefined]) = "<'p' {children: undefined}>"
#guard made (createElement (object [("children", number 1), ("id", text "a")]) [number 2]) = "<'p' {children: 2, id: 'a'}>"

/-- Wrong: one child is in an Array, too. -/
def alwaysArray (config : Data) (children : List Data) : Option Data := createElement config [.list children]
#guard made (alwaysArray null [text "x", text "y"]) = made (createElement null [text "x", text "y"])
#guard made (alwaysArray null [text "x"]) ≠ made (createElement null [text "x"])

/-! ## `cloneElement` -/

#guard made (clone [("id", text "a"), ("title", text "b")] (object [("lang", text "c"), ("id", text "d")])) = "<'p' key='k' {id: 'd', title: 'b', lang: 'c'}>"
#guard made (clone [("id", text "a")] null [text "x"]) = "<'p' key='k' {id: 'a', children: 'x'}>"
#guard made (clone [("children", text "x")] (object [("key", text "other")])) = "<'p' key='other' {children: 'x'}>"
-- *undefined* takes a property away, but not the key and the `ref`
#guard made (clone [("id", text "a"), ("ref", number 1)] (object [("id", undefined), ("ref", undefined), ("key", undefined)])) = "<'p' key='k' ref=1 {id: undefined, ref: 1}>"
#guard made (clone [("ref", number 1)] (object [("ref", null)])) = "<'p' key='k' {ref: null}>"

/-- Wrong: every property that `config` has is taken, as `Object.assign` does it. -/
def takesAll (ps config : List (String × Data)) : Option Data := jsx (ps.filter (fun p => !config.any (·.1 = p.1)) ++ config) (text "k")
#guard made (takesAll [("id", text "a")] [("title", text "b")]) = made (clone [("id", text "a")] (object [("title", text "b")]))
#guard made (takesAll [("ref", number 1)] [("ref", undefined)]) ≠ made (clone [("ref", number 1)] (object [("ref", undefined)]))
-- and a property that both have goes to the end there
#guard made (takesAll [("id", text "a"), ("title", text "b")] [("id", text "c")]) ≠ made (clone [("id", text "a"), ("title", text "b")] (object [("id", text "c")]))

/-! ## `isValidElement` -/

#guard (jsx []).bind (isValidElement loaded) = some true
#guard (clone [] null).bind (isValidElement loaded) = some true
#guard isValidElement loaded (.list []) = some false
#guard isValidElement loaded (text "p") = some false

/-- Wrong: everything that has a type and properties is an element. -/
def looksLikeOne : Data → Bool
  | .object ps => has ps (named u%"type") && has ps (named u%"props")
  | _ => false
#guard (jsx []).map looksLikeOne = some true
#guard some (looksLikeOne (object [("type", text "p"), ("props", object [])])) ≠ isValidElement loaded (object [("type", text "p"), ("props", object [])])
/-- Wrong: nothing is said of what is no element. `theorem isValidElement_iff` is true of this one, too, and `isValidElement_else` isn't. -/
def neverFalse (d : Data) : Option Bool := if isValidElement loaded d = some true then some true else none
#guard neverFalse (text "p") ≠ isValidElement loaded (text "p")

end Example.ReactElements
