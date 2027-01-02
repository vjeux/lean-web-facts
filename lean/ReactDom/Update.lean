import ReactDom.Nodes

/-!
# What React DOM 19.3.1 does to a page when it renders again

`render` takes what React has on the page and the next tree, and gives the operations that React asks of the DOM, in React's order, and what it has on the page then. Beside each rule stands its line in
`react-dom-client.production.js`. What a visitor has done to a node, such as the text in a field or the focus, stays as long as the node does. So it matters which nodes stay.

React keeps a **fiber** for each part of a tree that shows something. It compares the fibers of the last tree with the next tree, beginning at the top. Where the key and the type are the same, the fiber
and its node stay. New nodes are made in this first pass, each after its children. Then a second pass removes, moves and changes what is on the page.

Every element, function and Symbol counts as a new one here. React itself leaves out the work for an element that is the same object as before. The content of an element stands last among its
properties, as `createElement` puts it. `lake exe react-dom-check updates` holds this against React with random trees and random changes of them.
-/

namespace ReactDom.Page

open EcmaEngine

/-! ## What is asked of the DOM -/

/-- An operation of the DOM. Nodes have the numbers in which they were made, and the container is 0. -/
inductive Op where
  | createElement (node : Nat) (tag : Units)
  | createText (node : Nat) (data : Units)
  | append (parent child : Nat)
  | insertBefore (parent child before : Nat)
  | remove (parent child : Nat)
  | change (node : Nat) (c : Change)
  /-- `setTextContent`, line 1420: this text is all that the element has then. Where the element has one text already, that stays and gets other data. -/
  | content (node : Nat) (data : Units)
  /-- `node.nodeValue = data` -/
  | data (node : Nat) (data : Units)

/-! ## Fibers -/

/-- What an element has as its properties, and its content when that is one text or Number (`shouldSetTextContent`, line 15482). -/
structure Props where
  attributes : List (Units × Value)
  only : Option Value

/-- Where a fiber is, and what the last render said of it. -/
structure Place where
  /-- Its position among the children that its parent got, where *null* counts, too. -/
  index : Nat
  key : Option Units
  /-- Whether it has to be put at its place: it's new, or it was moved (`flags & 2`). -/
  isPlaced : Bool

/-- `old` is what was there before when the node stayed, and `gone` are the fibers that were taken away from this one. -/
inductive Fiber where
  | text (at_ : Place) (node : Nat) (data : Units) (old : Option Units)
  | element (at_ : Place) (node : Nat) (tag : Units) (props : Props) (old : Option Props) (gone children : List Fiber)
  | fragment (at_ : Place) (isNew : Bool) (gone children : List Fiber)

def Fiber.at_ : Fiber → Place
  | .text p .. | .element p .. | .fragment p .. => p

def Fiber.children : Fiber → List Fiber
  | .text .. => []
  | .element _ _ _ _ _ _ children | .fragment _ _ _ children => children

/-! ## Which fibers stay -/

/-- What a fiber is made for, line 3716. A list is a fragment without a key. Nothing, a Boolean and an empty text have no fiber. -/
inductive Form where
  | text
  | element (tag : Units)
  | fragment
deriving DecidableEq

def formOf : Tree → Option (Form × Option Units)
  | .nothing | .bool _ => none
  | .text s => if s.isEmpty then none else some (.text, none)
  | .number _ => some (.text, none)
  | .element tag key _ _ => some (.element tag, key)
  | .fragment key _ => some (.fragment, key)
  | .list _ => some (.fragment, none)

def Fiber.form : Fiber → Form
  | .text .. => .text
  | .element _ _ tag .. => .element tag
  | .fragment .. => .fragment

/-- What becomes of one child: the fiber that stays, when there is one, and whether it has to be put at its place. -/
structure Plan where
  index : Nat
  old : Option Fiber
  isPlaced : Bool

/-- `placeChild`, line 3612: a fiber stays where it is as long as it was behind all those that stayed before it. `last` is the last index of these. -/
def placeChild (tracks : Bool) (old : Option Fiber) (last index : Nat) : Plan × Nat :=
  match old with
  | none => ({ index, old, isPlaced := tracks }, last)
  | some f => if f.at_.index < last then ({ index, old, isPlaced := true }, last) else ({ index, old, isPlaced := false }, f.at_.index)

/-- `mapRemainingChildren`, line 3598: fibers by their key, or by their index. Of two with the same key the later one counts, at the place of the first one. -/
def nameOf (f : Fiber) : Nat ⊕ Units := match f.at_.key with
  | some k => .inr k
  | none => .inl f.at_.index

def remember (f : Fiber) : List Fiber → List Fiber
  | [] => [f]
  | g :: gs => if nameOf g == nameOf f then f :: gs else g :: remember f gs

def mapRemainingChildren (old : List Fiber) : List Fiber := old.foldl (fun gs f => remember f gs) []

/-- What a child is looked up by: its key, or its position. -/
def nameFor (index : Nat) : Option Units → Nat ⊕ Units
  | some k => .inr k
  | none => .inl index

def lookFor (rest : List Fiber) (name : Nat ⊕ Units) (form : Form) : Option Fiber := rest.find? fun f => nameOf f == name && f.form == form

def takeOut (rest : List Fiber) (name : Nat ⊕ Units) : Option Fiber → List Fiber
  | some _ => rest.filter (nameOf · != name)
  | none => rest

/-- The third loop of `reconcileChildrenArray`, line 3967: each child finds its fiber by its key. What is left over goes. -/
def fromMap (tracks : Bool) (rest : List Fiber) (last index : Nat) : List Tree → List (Option Plan) × List Fiber
  | [] => ([], rest)
  | t :: ts => match formOf t with
    | none => let (ps, gone) := fromMap tracks rest last (index + 1) ts; (none :: ps, gone)
    | some (form, key) =>
      let old := lookFor rest (nameFor index key) form
      let (p, last) := placeChild tracks old last index
      let (ps, gone) := fromMap tracks (takeOut rest (nameFor index key) old) last (index + 1) ts
      (some p :: ps, gone)

/-- The fiber that a child is compared with, and those behind it. Fibers of before have gaps where a child showed nothing. -/
def nextOld (index : Nat) (f : Fiber) (old : List Fiber) : Option Fiber × List Fiber := if f.at_.index > index then (none, f :: old) else (some f, old)

/-- A fiber for a child of another kind goes. -/
def outOf (here stays : Option Fiber) : List Fiber := if stays.isNone then here.toList else []

/-- `reconcileChildrenArray`, line 3905. As long as the keys are the same, the next fiber is the one of the next child. A child without a fiber ends that, as does another key. -/
def inOrder (tracks : Bool) (last index : Nat) : List Fiber → List Tree → List (Option Plan) × List Fiber
  | old, [] => ([], old)
  | [], ts => fromMap tracks [] last index ts
  | f :: old, t :: ts =>
    let (here, later) := nextOld index f old
    match formOf t with
    | none => fromMap tracks (mapRemainingChildren (f :: old)) last index (t :: ts)
    | some (form, key) =>
      if here.bind (·.at_.key) = key then
        let stays := here.filter (·.form == form)
        let (p, last) := placeChild tracks stays last index
        let (ps, gone) := inOrder tracks last (index + 1) later ts
        (some p :: ps, outOf here stays ++ gone)
      else fromMap tracks (mapRemainingChildren (f :: old)) last index (t :: ts)
termination_by _ ts => ts.length

/-- One child, line 4092 and 4233: a text takes the first fiber when that is a text. An element takes the first one with its key, when the type is the same, too. -/
def single (tracks : Bool) (old : List Fiber) (t : Tree) : Option Plan × List Fiber :=
  match formOf t with
  | none => (none, old)
  | some (.text, _) => match old with
    | f :: rest => if f.form == .text then (some ⟨0, some f, false⟩, rest) else (some ⟨0, none, tracks⟩, old)
    | [] => (some ⟨0, none, tracks⟩, [])
  | some (form, key) =>
    match old.dropWhile (·.at_.key != key) with
    | f :: rest => if f.form == form then (some ⟨0, some f, false⟩, old.takeWhile (·.at_.key != key) ++ rest) else (some ⟨0, none, tracks⟩, old)
    | [] => (some ⟨0, none, tracks⟩, old)

/-! ## The first pass: fibers and new nodes -/

/-- The operations so far, and the number of the next node. -/
structure Made where
  ops : List Op
  next : Nat

def Made.ask (m : Made) (ops : List Op) : Made := { m with ops := m.ops ++ ops }

mutual
/-- The nodes of a fiber that are children of the element around it. -/
def Fiber.hosts : Fiber → List Nat
  | .text _ node .. | .element _ node .. => [node]
  | .fragment _ _ _ children => hostsOf children
def hostsOf : List Fiber → List Nat
  | [] => []
  | f :: fs => f.hosts ++ hostsOf fs
end

/-- The content of an element when it's one text or Number. -/
def onlyOf : Tree → Option Value
  | .text s => some (.text s)
  | .number x => some (.number x)
  | _ => none

/-- The text of an element that has nothing else, line 14408. -/
def contentOps (node : Nat) (props : Props) : List Op := match props.only.bind Value.text? with
  | some s => [.content node s]
  | none => []

/-- `completeWork`, line 8454: a new element gets its children first, and then its properties. -/
def newElement (node : Nat) (tag : Units) (props : Props) (children : List Fiber) : List Op :=
  .createElement node tag :: (hostsOf children).map (.append node) ++ (initialChanges tag props.attributes).map (.change node) ++ contentOps node props

mutual
/-- `reconcileChildFibersImpl`, line 4078: the fibers for the content of an element, a fragment or the root, and those that go. A fragment without a key at the top is only what is in it. -/
def children (tracks : Bool) (old : List Fiber) (content : Tree) (m : Made) : List Fiber × List Fiber × Made :=
  match content with
  | .fragment none t => level tracks old t m
  | t => level tracks old t m
termination_by (sizeOf content, 3)
/-- The same for what isn't such a fragment: a list, or one child. -/
def level (tracks : Bool) (old : List Fiber) (t : Tree) (m : Made) : List Fiber × List Fiber × Made :=
  match t with
  | .list ts => items tracks old ts m
  | t => let (p, gone) := single tracks old t; let (f, m) := fiber p t m; (f.toList, gone, m)
termination_by (sizeOf t, 2)
/-- The children of a list. -/
def items (tracks : Bool) (old : List Fiber) (ts : List Tree) (m : Made) : List Fiber × List Fiber × Made :=
  let (ps, gone) := inOrder tracks 0 0 old ts
  let (fs, m) := fibers ps ts m
  (fs, gone, m)
termination_by (sizeOf ts, 1)
/-- `beginWork` and `completeWork` for one child. -/
def fiber (plan : Option Plan) (t : Tree) (m : Made) : Option Fiber × Made :=
  match plan with
  | none => (none, m)
  | some p =>
    let at_ (key : Option Units) : Place := { index := p.index, key, isPlaced := p.isPlaced }
    let text (s : Units) : Option Fiber × Made := match p.old with
      | some (.text _ node data _) => (some (.text (at_ none) node s (some data)), m)
      | _ => (some (.text (at_ none) m.next s none), { ops := m.ops ++ [.createText m.next s], next := m.next + 1 })
    let fragment (key : Option Units) (r : List Fiber × List Fiber × Made) : Option Fiber × Made := (some (.fragment (at_ key) p.old.isNone r.2.1 r.1), r.2.2)
    match t with
    | .nothing | .bool _ => (none, m)
    | .text s => text s
    | .number x => text (numberText x)
    | .list ts => fragment none (items p.old.isSome (p.old.elim [] Fiber.children) ts m)
    | .fragment key content => fragment key (children p.old.isSome (p.old.elim [] Fiber.children) content m)
    | .element tag key attributes content =>
      let props : Props := { attributes, only := onlyOf content }
      let was := p.old.elim [] Fiber.children
      let (fs, gone, m) := if props.only.isSome then ([], was, m) else children p.old.isSome was content m
      match p.old with
      | some (.element _ node _ before _ _ _) => (some (.element (at_ key) node tag props (some before) gone fs), m)
      | _ => (some (.element (at_ key) m.next tag props none [] fs), { ops := m.ops ++ newElement m.next tag props fs, next := m.next + 1 })
termination_by (sizeOf t, 1)
def fibers (plans : List (Option Plan)) (ts : List Tree) (m : Made) : List Fiber × Made :=
  match plans, ts with
  | p :: ps, t :: ts => let (f, m) := fiber p t m; let (fs, m) := fibers ps ts m; (f.toList ++ fs, m)
  | _, _ => ([], m)
termination_by (sizeOf ts, 0)
end

/-! ## The second pass: what is on the page -/

/-- `===`. Two functions or Symbols are others. -/
def isSame : Value → Value → Bool
  | .nothing, .nothing => true
  | .bool a, .bool b => a == b
  | .text s, .text t => s == t
  | .number (.zero _), .number (.zero _) => true
  | .number x, .number y => x != .nan && x == y
  | _, _ => false

/-- What every object has, too: `lastProps["toString"]` is a function. -/
def inherited : List String := ["constructor", "toString", "valueOf", "toLocaleString", "isPrototypeOf", "propertyIsEnumerable", "hasOwnProperty", "__proto__", "__defineGetter__", "__defineSetter__",
  "__lookupGetter__", "__lookupSetter__"]

/-- `lastProps[name]` -/
def valueBefore (last : List (Units × Value)) (name : Units) : Value := (last.lookup name).getD (if isOneOf name inherited then .code else .nothing)

/-- `updateProperties`, line 15035: first what isn't there any more, and then what has another value. -/
def changes (tag : Units) (last next : List (Units × Value)) : List Change :=
  (last.filterMap fun p => if isNothing p.2 || next.any (·.1 == p.1) then none else setProp tag p.1 .nothing) ++
  (next.filterMap fun p => if isSame p.2 (valueBefore last p.1) then none else setProp tag p.1 p.2)

mutual
/-- `getHostSibling`, line 9236: the first node of these fibers that is at its place already. -/
def Fiber.stable? : Fiber → Option Nat
  | .text p node .. | .element p node .. => if p.isPlaced then none else some node
  | .fragment p _ _ children => if p.isPlaced then none else stableOf children
def stableOf : List Fiber → Option Nat
  | [] => none
  | f :: fs => f.stable?.or (stableOf fs)
end

/-- `commitDeletionEffectsOnFiber`, line 10201 -/
def removals (parent : Nat) (gone : List Fiber) : List Op := (hostsOf gone).map (.remove parent)

/-- `insertBefore`, or `appendChild` when there is no node behind it. -/
def putOp (parent : Nat) (before : Option Nat) (n : Nat) : Op := match before with | some b => .insertBefore parent n b | none => .append parent n

/-- `commitReconciliationEffects`, line 10909: the nodes of a fiber come before the next one that is at its place already, or to the end. -/
def placing (parent : Nat) (before : Option Nat) (isPlaced : Bool) (hosts : List Nat) : List Op := if isPlaced then hosts.map (putOp parent before) else []

/-- The text that is all that an element has, when it's another one than before. -/
def contentChange (node : Nat) (last next : Option Value) : List Op := match next with
  | some v => if last.any (isSame v) then [] else (v.text?.map (.content node)).toList
  | none => []

/-- What changes of an element that stayed, line 10714. -/
def updates (node : Nat) (tag : Units) (last next : Props) : List Op := (changes tag last.attributes next.attributes).map (.change node) ++ contentChange node last.only next.only

/-- Where a text was all that an element had, it goes first: before the first new child is put there, line 10950, or line 10724 when there is none. -/
def reset (node : Nat) (last next : Props) : List Op := if last.only.isSome && next.only.isNone then [.content node []] else []

mutual
/-- `commitMutationEffectsOnFiber`, line 10497. `before` is the first node behind this fiber that is at its place already. -/
def commit (parent : Nat) (before : Option Nat) : Fiber → List Op
  | .text p node _ none => placing parent before p.isPlaced [node]
  | .text p node data (some last) => placing parent before p.isPlaced [node] ++ if last == data then [] else [.data node data]
  | .element p node _ _ none _ _ => placing parent before p.isPlaced [node]
  | .element p node tag props (some last) gone children =>
    if children.isEmpty then removals node gone ++ placing parent before p.isPlaced [node] ++ reset node last props ++ updates node tag last props
    else reset node last props ++ removals node gone ++ commitAll node none children ++ placing parent before p.isPlaced [node] ++ updates node tag last props
  | .fragment p _ gone children => removals parent gone ++ commitAll parent before children ++ placing parent before p.isPlaced (hostsOf children)
def commitAll (parent : Nat) (before : Option Nat) : List Fiber → List Op
  | [] => []
  | f :: fs => commit parent ((stableOf fs).or before) f ++ commitAll parent before fs
end

/-! ## A render -/

/-- What React has for a root: its fibers, and the number of the next node. -/
structure Root where
  fibers : List Fiber := []
  next : Nat := 1

/-- `root.render(t)`, and what is asked of the DOM for it. As long as there are no fibers, the container is emptied first, line 9922. -/
def Root.render (root : Root) (t : Tree) : Root × List Op :=
  let (fs, gone, m) := children true root.fibers t { ops := [], next := root.next }
  ({ fibers := fs, next := m.next }, m.ops ++ (if root.fibers.isEmpty then [.content 0 []] else []) ++ removals 0 gone ++ commitAll 0 none fs)

end ReactDom.Page
