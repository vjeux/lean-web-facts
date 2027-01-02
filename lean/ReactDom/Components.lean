import ReactDom.Node

/-!
# Components on a server

What a component shows is what its function returns. `expand` puts that in its place, and so on until no component is left. So React's two halves come apart here: what a function of the page returns,
which React DOM only asks for, and what it writes for a tree without components (`Server.lean`).

A function gets its properties, and with hooks it can ask for two things more: the value of a context, and a name from `useId`. Both depend on where the component is (`Place`). Nothing else of
React's goes in, and nothing but the one bit `usedId` comes out: what hooks keep is forgotten when the function has returned (`resetHooksState`, line 3270 in
`react-dom-server-legacy.browser.production.js` of version 19.3.1). `Hooks.lean` says how that goes.
-/

namespace ReactDom

open EcmaEngine Facts.Pieces

/-! ## The names that `useId` makes -/

/-- Where something is in the tree, line 3089. The bits of `id` say at which place it's in each Array around it, and the first one of them says where they begin. -/
structure TreeContext where
  id : Nat := 1
  overflow : Units := []
deriving DecidableEq

/-- `32 - clz32(n)`: how many binary digits a number has -/
def bits (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

/-- `getTreeId`, line 3090 -/
def getTreeId (c : TreeContext) : Units := Ecma.Machine.Prim.digitUnits 32 (c.id - 2 ^ (bits c.id - 1)) ++ c.overflow

/-- `pushTreeContext`, line 3095: the place of the element `index` of an Array with `total` elements. When 30 bits aren't enough, the ones behind go into `overflow`, five in one digit. -/
def pushTreeContext (c : TreeContext) (total index : Nat) : TreeContext :=
  let length := bits c.id - 1
  let place := c.id - 2 ^ length
  if 30 < bits total + length then
    let over := length - length % 5
    let length := length - over
    { id := (1 <<< (bits total + length)) ||| ((index + 1) <<< length) ||| (place >>> over), overflow := Ecma.Machine.Prim.digitUnits 32 (place % 2 ^ over) ++ c.overflow }
  else { id := (1 <<< (bits total + length)) ||| ((index + 1) <<< length) ||| place, overflow := c.overflow }

/-- `makeId`, line 442: the name for the call number `localId` of `useId` in a component -/
def makeId (idPrefix treeId : Units) (localId : Nat) : Units :=
  ("_" : Units) ++ idPrefix ++ ("R_" : Units) ++ treeId ++ (if 0 < localId then ("H" : Units) ++ Ecma.Machine.Prim.digitUnits 32 localId else []) ++ ("_" : Units)

/-! ## Where a component is -/

/-- What a component can learn of where it is. -/
structure Place where
  /-- `_currentValue2` of each context: the value of the closest provider, and the one that `createContext` got where there is none -/
  contexts : List (Ecma.Ref × Data) := []
  /-- `identifierPrefix`, which the page can give to `renderToString` -/
  idPrefix : Units := []
  treeContext : TreeContext := {}

/-- `pushProvider`, line 4960: another value of a context from here on -/
def Place.with (p : Place) (context : Ecma.Ref) (value : Data) : Place :=
  { p with contexts := (context, value) :: p.contexts.filter (·.1 ≠ context) }

/-- What the functions of a page return: for the one at `f`, with these properties, at this place, a value, and whether it has asked for a name. It says nothing where the function throws an error,
or where nothing is known of it.

That this is a function takes something for granted: what a component returns depends on its properties and its place alone, and it changes nothing that another component reads, such as a variable
that counts how often it was called. Of a page where that isn't so, nothing that uses `expand` is true. -/
abbrev Render := (f : Ecma.Ref) → (props : Data) → (place : Place) → Option (Node × Bool)

/-! ## Without components -/

section
variable (render : Render)

mutual
/-- A value without components: in the place of each of them is a fragment with what it returns, and so on. When nothing is said of one component, nothing is said of the whole. So it is when more
than `room` calls would be in each other. -/
def expand : (room : Nat) → Place → Node → Option Node
  | 0, _, _ => none
  | room + 1, p, node => match node with
    | .undefined | .null | .bool _ | .text _ | .number _ | .code => some node
    | .array items => (expandAll room p items.length 0 items).map .array
    | .element type key props => (expandProps room p props).map (.element type key)
    | .component f key props => (render f props p).bind fun (content, usedId) =>
      -- line 4340
      (expand room (if usedId then { p with treeContext := pushTreeContext p.treeContext 1 0 } else p) content).map fun content => .element .fragment key [("children", content)]
    | .provider context key value content => (expand room (p.with context value) content).map fun content => .element .fragment key [("children", content)]
/-- The elements of an Array, line 5373, from the one with the number `index` on. Each has a place of its own. -/
def expandAll : (room : Nat) → Place → (total index : Nat) → List Node → Option (List Node)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, _, [] => some []
  | room + 1, p, total, index, n :: ns => match expand room { p with treeContext := pushTreeContext p.treeContext total index } n, expandAll room p total (index + 1) ns with
    | some n, some ns => some (n :: ns)
    | _, _ => none
/-- The properties of an element. Only its content is rendered. -/
def expandProps : (room : Nat) → Place → List (Units × Node) → Option (List (Units × Node))
  | 0, _, _ => none
  | _ + 1, _, [] => some []
  | room + 1, p, (name, n) :: ps => match if name = ("children" : Units) then expand room p n else some n, expandProps room p ps with
    | some n, some ps => some ((name, n) :: ps)
    | _, _ => none
end

end

end ReactDom
