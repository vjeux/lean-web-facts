import ReactDom.Client

/-!
# What React keeps in a browser

The values that a page and React hand to each other, and what the functions of `Fibers.lean` and of `Client/` share.
-/

namespace ReactDom.Client

open EcmaEngine
open ReactDom.Page (Op)

/-! ## The values of a page -/

mutual
/-- A value, as React sees it. Each object has a number of its own, and beside it stands what React sees in it. So two values can be compared as `Object.is` does, which decides whether a component is
skipped, whether a state has changed, and whether an effect runs again. -/
inductive Val where
  | undefined
  | null
  | bool (b : Bool)
  | text (s : Units)
  | number (x : Binary64)
  /-- `Symbol.for(name)` -/
  | symbol (name : String)
  | obj (number : Nat) (what : What)
inductive What where
  | function
  | list (items : List Val)
  /-- an object with these properties, such as those of an element -/
  | object (ps : List (Units × Val))
  /-- what `jsx` and `createElement` return. The type is a tag, one of React's Symbols, or a component. -/
  | element (type : Val) (key : Option Units) (props : Val)
  /-- an object of which React only has to know which one it is -/
  | other
end

instance : Inhabited Val := ⟨.undefined⟩

/-- `Object.is(a, b)` -/
def objectIs : Val → Val → Bool
  | .undefined, .undefined | .null, .null => true
  | .bool a, .bool b => a == b
  | .text s, .text t => s == t
  | .number x, .number y => x == y
  | .symbol s, .symbol t => s == t
  | .obj n _, .obj m _ => n == m
  | _, _ => false

/-- `a === b`. Only for Numbers that's something else: *NaN* isn't the same as itself, and the two zeros are. -/
def isEqual : Val → Val → Bool
  | .number x, .number y => Page.isSame (.number x) (.number y)
  | a, b => objectIs a b

/-- `v.name`, for an object whose properties are known -/
def Val.get (v : Val) (name : Units) : Val := match v with
  | .obj _ (.object ps) => (ps.lookup name).getD .undefined
  | _ => .undefined

/-! ## The properties of an element, for the functions of `Client.lean` -/

/-- What these functions see in a value. They treat all objects but functions alike. -/
def Val.toNode : Val → Node
  | .undefined => .undefined
  | .null => .null
  | .bool b => .bool b
  | .text s => .text s
  | .number x => .number x
  | .symbol _ | .obj _ .function => .code
  | .obj .. => .array []

def nodesOf (ps : List (Units × Val)) : List (Units × Node) := ps.map fun (name, v) => (name, v.toNode)

/-- The properties before and now. Where both have the very same value, there is nothing to do, and it's as if it weren't there. (Of two objects and of two Symbols these functions don't see it.) -/
def nodesOfBoth (last next : List (Units × Val)) : List (Units × Node) × List (Units × Node) :=
  let stays (name : Units) : Bool := match last.lookup name, next.lookup name with
    | some v, some w => isEqual v w
    | _, _ => false
  let of := fun ((name, v) : Units × Val) => (name, if stays name then .undefined else v.toNode)
  (last.map of, next.map of)

/-! ## The store -/

/-- `FiberNode`, line 2637. The tags are 3 for the root, 5 for an element, 6 for a text and 7 for a fragment. -/
structure FiberNode where
  tag : Nat := 0
  key : Option Units := none
  /-- the tag of an element, and *null* for what has no type -/
  type : Val := .null
  /-- The node of the page, by its number. -/
  stateNode : Option Nat := none
  return_ : Option Nat := none
  child : Option Nat := none
  sibling : Option Nat := none
  index : Nat := 0
  /-- What a fiber is made for: the properties of an element, or the text or the content of the others. -/
  pendingProps : Val := .null
  memoizedProps : Val := .null
  flags : Nat := 0
  subtreeFlags : Nat := 0
  deletions : Option (List Nat) := none
  alternate : Option Nat := none

/-- React's variables, and what the page has of its own. -/
structure Store (W : Type) where
  page : W
  /-- Each fiber has the number of its place here. -/
  fibers : Array FiberNode := #[]
  nextNode : Nat := 1
  nextObject : Nat := 0
  ops : List Op := []
  names : Names := []

/-- The number of the next fiber. No list of fibers is longer. -/
def Store.nextFiber {W : Type} (s : Store W) : Nat := s.fibers.size

/-- What is thrown. -/
inductive Thrown where
  /-- an error, or any other value of the page -/
  | error (v : Val)

/-- Something that happens to all this. It comes to its end with a value, or something is thrown, and what has happened until then stays. Or nothing is said (`stops`). -/
abbrev React (W α : Type) := ExceptT Thrown (StateT (Store W) Option) α

/-- Nothing is said here. -/
def stops {W α : Type} : React W α := ExceptT.mk fun _ => none

section
variable {W : Type}

def read (f : Nat) : React W FiberNode := do (← get).fibers[f]?
def write (f : Nat) (change : FiberNode → FiberNode) : React W Unit := modify fun s => { s with fibers := s.fibers.modify f change }
def ask (ops : List Op) : React W Unit := modify fun s => { s with ops := s.ops ++ ops }

/-- `createFiberImplClass`, line 2661 -/
def createFiber (tag : Nat) (pendingProps : Val) (key : Option Units) (type : Val := .null) : React W Nat := do
  let f := (← get).nextFiber
  modify fun s => { s with fibers := s.fibers.push { tag, pendingProps, key, type } }
  return f

/-- `createWorkInProgress`, line 2668 -/
def createWorkInProgress (current : Nat) (pendingProps : Val) : React W Nat := do
  let c ← read current
  let f ← match c.alternate with
    | none => do
      let f ← createFiber c.tag pendingProps c.key c.type
      write f ({ · with stateNode := c.stateNode, alternate := some current })
      write current ({ · with alternate := some f })
      pure f
    | some f => do
      write f ({ · with pendingProps, type := c.type, flags := 0, subtreeFlags := 0, deletions := none })
      pure f
  write f ({ · with flags := c.flags &&& 1206910976, child := c.child, memoizedProps := c.memoizedProps, sibling := c.sibling, index := c.index })
  return f

def newObject (what : What) : React W Val := modifyGet fun s => (.obj s.nextObject what, { s with nextObject := s.nextObject + 1 })

end

end ReactDom.Client
