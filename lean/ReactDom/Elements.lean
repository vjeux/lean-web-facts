import Facts.Data
import ReactDom.Components

/-!
# What `jsx` and `createElement` of React 19.3.1 return

An element is an object with five properties. `jsx` and `createElement` say as functions on data which one comes back (spec 031 DEC-5). Beside each rule stands its line in
`react-jsx-runtime.production.js` or in `react.production.js`, as npm has them for version 19.3.1. They give nothing where React throws an error, and where nothing is said here: where code of
the page would run to make a text of a key, for a name `__proto__` that would be copied, and for a type that has `defaultProps`.

`nodeOf` reads such data as React DOM does on a server, as a `Node`. So what a component returns and what React writes for it meet there (spec 031 FR8). `Children.lean` has `cloneElement`,
`isValidElement` and `Children.map`.

`lake exe react-dom-check elements` holds all three against React itself.
-/

namespace ReactDom.Elements

open Ecma Ecma.Machine EcmaEngine Facts.Pieces

/-! ## Objects -/

/-- The names that React looks at. -/
def named (s : Utf16) : Text := .ofLiteral s

/-- What an object has under a name, and *undefined* when it has no such property. The prototype of all objects has none of the names that are asked for here. -/
def get (ps : List (Text × Data)) (s : Text) : Data := match ps.find? (·.1 = s) with
  | some p => p.2
  | none => .val .undefined

def has (ps : List (Text × Data)) (s : Text) : Bool := ps.any (·.1 = s)

/-- `props[s] = v`: a property that is there keeps its place. -/
def put (ps : List (Text × Data)) (s : Text) (v : Data) : List (Text × Data) :=
  if has ps s then ps.map fun p => if p.1 = s then (s, v) else p else ps ++ [(s, v)]

/-- The number that a name is, if it is an array index. -/
def indexOf (s : Text) : Option Nat := Prim.arrayIndex? (M := model .v8) s

/-- The order in which `for…in` comes to the properties of an object (§10.1.11.1): array indices first, the smallest in front, and then the others as they were made. -/
def inOrder {α : Type} (ps : List (Text × α)) : List (Text × α) :=
  ((ps.filterMap fun p => (indexOf p.1).map fun i => (i, p)).mergeSort fun a b => a.1 ≤ b.1).map (·.2) ++ ps.filter fun p => (indexOf p.1).isNone

/-- What a loop `for (name in config) copy[name] = config[name]` makes, when it leaves some names out. An assignment to `__proto__` makes no property, and nothing is said of it. -/
def copy (ps : List (Text × Data)) (without : List Text) : Option (List (Text × Data)) :=
  if has ps (named u%"__proto__") then none else some ((inOrder ps).filter fun p => !without.contains p.1)

/-- `"" + v`, for a value that is no object. Of a Symbol it's an error. -/
def textOf : Data → Option Text
  | .val .undefined => some (named u%"undefined")
  | .val .null => some (named u%"null")
  | .val (.bool b) => some (if b then named u%"true" else named u%"false")
  | .val (.str s) => some s
  | .val (.num x) => some (.ofUnits (numberText x))
  | .val (.big n) => some (.ofUnits (toString (n : Int)))
  | _ => none

def isUndefined : Data → Bool
  | .val .undefined => true
  | _ => false

/-! ## Elements -/

/-- What has to be known of the loaded script. -/
structure Loaded where
  /-- `Symbol.for("react.transitional.element")` -/
  element : Ref
  /-- `Symbol.for("react.fragment")` -/
  fragment : Ref
  /-- whether an object is a function -/
  isFunction : Ref → Bool
  /-- whether an object has a property `defaultProps`, of its own or from a prototype -/
  hasDefaults : Ref → Bool
  /-- whether `createContext` has made an object -/
  isContext : Ref → Bool

section
variable (L : Loaded)

/-- The object that both functions return, line 21 of the first file and 80 of the second one. Its `ref` is `props.ref`, or *null*. -/
def elementOf (type key : Data) (props : List (Text × Data)) : Data :=
  let ref := get props (named u%"ref")
  .object [(named u%"$$typeof", .val (.sym L.element)), (named u%"type", type), (named u%"key", key), (named u%"ref", if isUndefined ref then .val .null else ref), (named u%"props", .object props)]

/-- The key of an element: the text of what `config.key` is, or of `other` when that is *undefined*. Without either it's *null*. -/
def keyOf (config : List (Text × Data)) (other : Data) : Option Data :=
  let text (d : Data) : Option Data := (textOf d).map fun s => .val (.str s)
  let own := get config (named u%"key")
  -- line 15 makes a text of `maybeKey` also when line 16 takes another one
  match isUndefined other, isUndefined own with
  | true, true => some (.val .null)
  | true, false => text own
  | false, true => text other
  | false, false => (text other).bind fun _ => text own

/-- Line 17: whether the properties of an element that `jsx` makes are the very object that it got. Otherwise they are in a new one. -/
def keepsProps (config : List (Text × Data)) : Bool := !has config (named u%"key")

/-- `jsxProd(type, config, maybeKey)`, line 13. It's `jsx` and `jsxs`. -/
def jsx : List Data → Option Data
  | type :: .object config :: more => do
    let key ← keyOf config (more.head?.getD (.val .undefined))
    let props ← if keepsProps config then some config else copy config [named u%"key"]
    return elementOf L type key props
  | _ => none

/-- Whether `type && type.defaultProps` is *undefined* or the type itself, so that line 471 of `createElement` does nothing. -/
def hasNoDefaults : Data → Bool
  | .val (.obj r) => !L.hasDefaults r
  | .object ps => !has ps (named u%"defaultProps")
  | _ => true

/-- What a loop over the names of a value finds. Nothing is said of a String, whose characters have names, of an Array and of a function. -/
def propertiesOf : Data → Option (List (Text × Data))
  | .object ps => some ps
  | .val .undefined | .val .null | .val (.bool _) | .val (.num _) | .val (.big _) | .val (.sym _) => some []
  | _ => none

/-- Line 464, and 428 of `cloneElement`: what follows `config` is in `children`, one argument as it is, also when that is *undefined*, and more of them as an Array. -/
def withChildren (props : List (Text × Data)) : List Data → List (Text × Data)
  | [] => props
  | [child] => put props (named u%"children") child
  | children => put props (named u%"children") (.list children)

/-- `createElement(type, config, ...children)`, line 453. Its `props` is always a new object, without `key`, `__self` and `__source`. A value without properties can be in the place of `config`. -/
def createElement : List Data → Option Data
  | [] => some (elementOf L (.val .undefined) (.val .null) [])
  | type :: more => do
    guard (hasNoDefaults L type)
    let config ← propertiesOf (more.head?.getD (.val .undefined))
    let key ← keyOf config (.val .undefined)
    let props ← copy config [named u%"key", named u%"__self", named u%"__source"]
    return elementOf L type key (withChildren props (more.drop 1))

/-! ## What React DOM sees in an element -/

/-- What a value without parts is for React. Nothing is said of a BigInt. -/
def plainNode : Val sorts → Option Node
  | .undefined => some .undefined
  | .null => some .null
  | .bool b => some (.bool b)
  | .str s => some (.text s.units)
  | .num x => some (.number x)
  | .sym _ => some .code
  | .obj r => if L.isFunction r then some .code else none
  | _ => none

/-- The type of an element that isn't a component. -/
def kindOf : Val sorts → Option Kind
  | .str tag => some (.tag tag.units)
  | .sym r => if r = L.fragment then some .fragment else none
  | _ => none

/-- The key of an element that one of the functions above has made. -/
def keyUnits : Val sorts → Option (Option Units)
  | .null => some none
  | .str s => some (some s.units)
  | _ => none

mutual
/-- What some data are for React, when a component returns them, or when they are `children`. -/
def nodeOf : Data → Option Node
  | .val v => plainNode L v
  | .list ds => match nodesOf ds with
    | some ns => some (.array ns)
    | none => none
  | .object [(a, .val (.sym mark)), (b, .val type), (c, .val key), (d, _), (e, .object props)] =>
    if [a, b, c, d, e] = [named u%"$$typeof", named u%"type", named u%"key", named u%"ref", named u%"props"] ∧ mark = L.element then
      match type, keyUnits key with
      | .obj f, some key =>
        if L.isFunction f then some (.component f key (.object props))
        else if L.isContext f then (childrenOf props).map (.provider f key (get props (named u%"value")))
        else none
      | type, some key => match kindOf L type, propsOf props with
        | some type, some ps => some (.element type key ((inOrder ps).map fun p => (p.1.units, p.2)))
        | _, _ => none
      | _, none => none
    else none
  | _ => none
def nodesOf : List Data → Option (List Node)
  | [] => some []
  | d :: ds => match nodeOf d, nodesOf ds with
    | some n, some ns => some (n :: ns)
    | _, _ => none
/-- The properties of an element. An object as `ref` is like a function there: on a server nobody looks at it. -/
def propsOf : List (Text × Data) → Option (List (Text × Node))
  | [] => some []
  | (s, d) :: ps => match (match d with | .object _ => if s = named u%"ref" then some .code else nodeOf d | _ => nodeOf d), propsOf ps with
    | some n, some ns => some ((s, n) :: ns)
    | _, _ => none
/-- What is in `children`. -/
def childrenOf : List (Text × Data) → Option Node
  | [] => some .undefined
  | (s, d) :: ps => if s = named u%"children" then nodeOf d else childrenOf ps
end

/-- What the functions of a page show, when `render` says which data they return. -/
def shown (render : (f : Ref) → (props : Data) → (place : Place) → Option (Data × Bool)) : Render := fun f props place => match render f props place with
  | some (d, usedId) => (nodeOf L d).map (·, usedId)
  | none => none

end

end ReactDom.Elements
