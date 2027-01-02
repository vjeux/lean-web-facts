import Facts.Data
import ReactDom.Html

/-!
# What React gets

`Node` has the values of JavaScript that React can be given to render: Strings, Numbers, Arrays, and elements as `jsx` and `createElement` make them. An element has a type, a key and properties, and
its content is the property `children` among the others. An element whose type is a function of the page is a `component`. `treeOf` says which `Tree` such a value is, when it has none of these:
what a component shows is what its function returns, and `expand` (`Components.lean`) puts that in its place. So a theorem can speak of what React really gets, and of the tree that a person means.
-/

namespace ReactDom

open EcmaEngine

/-- The type of an element that is written as it is. -/
inductive Kind where
  | tag (name : Units)
  /-- `Symbol.for("react.fragment")` -/
  | fragment
deriving DecidableEq

/-- A value that React is given to render, or that an attribute has. -/
inductive Node where
  | undefined
  | null
  | bool (b : Bool)
  | text (s : Units)
  | number (x : Binary64)
  /-- a function or a Symbol -/
  | code
  | array (items : List Node)
  /-- An element. Its properties stand in the order in which `for…in` goes through them, each name once. -/
  | element (type : Kind) (key : Option Units) (props : List (Units × Node))
  /-- An element whose type is a function of the page, the one at `f`. React doesn't look at its properties, and only hands them over. So they can be any data. -/
  | component (f : Ecma.Ref) (key : Option Units) (props : Facts.Pieces.Data)
  /-- `<Context value={value}>{content}</Context>`, for the object at `context` that `createContext` has made -/
  | provider (context : Ecma.Ref) (key : Option Units) (value : Facts.Pieces.Data) (content : Node)
deriving Inhabited

/-- What an attribute has, when it isn't an object. -/
def Node.value? : Node → Option Value
  | .undefined | .null => some .nothing
  | .bool b => some (.bool b)
  | .text s => some (.text s)
  | .number x => some (.number x)
  | .code => some .code
  | .array _ | .element .. | .component .. | .provider .. => none

/-- The attributes among the properties of an element. -/
def attributesOf : List (Units × Node) → Option (List (Units × Value))
  | [] => some []
  | (name, v) :: ps => if name = ("children" : Units) then attributesOf ps else
    match v.value?, attributesOf ps with
    | some v, some vs => some ((name, v) :: vs)
    | _, _ => none

mutual
/-- The tree that a value is, when it's one: no object among its attributes, no function as its content, and no component in it. -/
def treeOf : Node → Option Tree
  | .undefined | .null => some .nothing
  | .bool b => some (.bool b)
  | .text s => some (.text s)
  | .number x => some (.number x)
  | .code | .component .. | .provider .. => none
  | .array items => match treesOf items with
    | some ts => some (.list ts)
    | none => none
  | .element .fragment key props => match contentOf props with
    | some t => some (.fragment key t)
    | none => none
  | .element (.tag tag) key props => match attributesOf props, contentOf props with
    | some vs, some t => some (.element tag key vs t)
    | _, _ => none
def treesOf : List Node → Option (List Tree)
  | [] => some []
  | v :: vs => match treeOf v, treesOf vs with
    | some t, some ts => some (t :: ts)
    | _, _ => none
/-- The tree of `children`. Without that property there is nothing. -/
def contentOf : List (Units × Node) → Option Tree
  | [] => some .nothing
  | (name, v) :: ps => if name = ("children" : Units) then treeOf v else contentOf ps
end

end ReactDom
