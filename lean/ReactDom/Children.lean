import ReactDom.Elements

/-!
# What `cloneElement`, `isValidElement` and `Children.map` of React 19.3.1 return

One function here for each of `react.production.js` of version 19.3.1, with its line beside it: `isValidElement`, `cloneElement`, and `Children.map` with everything under it, and then `forEach`,
`count`, `toArray` and `only`, which use the same. They are functions on data, as `jsx` and `createElement` in `Elements.lean`.

What the page's function returns for a child is an argument here. It can change something of the page, so it gets a state and gives one. What it gets as `this` is a part of it. One thing is taken for
granted, as it is of all data (spec 031 DEC-5): the function changes none of the data that it's given. So it changes no Array that React is going through, and no element in it. If it gave the next
child another key, React would make another name for that one than is said here.

Data don't say which object something is either. So the text beside a function says whether an element or its `props` is a new one.

Nothing comes back where React or the page's function throws an error, and where nothing is said here: of an object that can be gone through and isn't an Array, of a promise, of a lazy component, of
an element whose `props` is an Array or a function, and of an element or a portal whose key is something else than a text, *null* or *undefined*. React makes some of these itself: `jsx("i", [])` gives
an element with such `props`, and `cloneElement({key: 7})` one with such a key, of which React's `toArray` makes `.$7`.

`lake exe react-dom-check elements` holds all of this against React itself, and compares which objects are new, too.
-/

namespace ReactDom.Elements

open Ecma Ecma.Machine EcmaEngine Facts.Pieces

section
variable (L : Loaded)

/-- Whether an object has this Symbol as its `$$typeof`. -/
def isMarked (mark : Ref) (ps : List (Text × Data)) : Bool := match get ps (named u%"$$typeof") with
  | .val (.sym r) => r == mark
  | _ => false

/-- `isValidElement(object)`, line 93. Nothing is said of an object that isn't data, but for a function. -/
def isValidElement : Data → Option Bool
  | .object ps => some (isMarked L.element ps)
  | .val (.obj r) => if L.isFunction r then some false else none
  | .content _ => none
  | _ => some false

/-- `cloneElement(element, config, ...children)`, line 413. Its `props` is always a new object: that of `element`, and then what `config` has, without `key`, `__self`, `__source` and a `ref` that is
*undefined*. Nothing is said of an `element` that isn't an object. -/
def cloneElement : List Data → Option Data
  | .object element :: more => do
    let old ← propertiesOf (get element (named u%"props"))
    let config ← propertiesOf (more.head?.getD (.val .undefined))
    let noRef := if isUndefined (get config (named u%"ref")) then [named u%"ref"] else []
    let new ← copy config ([named u%"key", named u%"__self", named u%"__source"] ++ noRef)
    let key ← if isUndefined (get config (named u%"key")) then some (get element (named u%"key")) else keyOf config (.val .undefined)
    let props := new.foldl (fun props p => put props p.1 p.2) (← copy old [])
    return elementOf L (get element (named u%"type")) key (withChildren props (more.drop 1))
  | _ => none

end

end ReactDom.Elements

namespace ReactDom.Children

open Ecma Ecma.Machine EcmaEngine Facts.Pieces Elements

/-! ## Keys -/

/-- `escape(key)`, line 100 -/
def escape (key : Units) : Units := ("$" : Units) ++ key.flatMap fun u => if u = 0x3D then ("=0" : Units) else if u = 0x3A then ("=2" : Units) else [u]

/-- `key.replace(userProvidedKeyEscapeRegex, "$&/")`, line 109: one more `/` where some of them end -/
def moreSlashes : Units → Units
  | [] => []
  | u :: us => if u = 0x2F ∧ us.head? ≠ some 0x2F then u :: 0x2F :: moreSlashes us else u :: moreSlashes us

section
variable (L : Loaded)

/-- `d.key`: a text, or `some none` when it's *null* or *undefined*, as it is of everything that is no object. Nothing is said of another key. -/
def keyIn : Data → Option (Option Units)
  | .object ps => match get ps (named u%"key") with
    | .val .undefined => some none
    | .val v => keyUnits v
    | _ => none
  | .val (.obj r) => if L.isFunction r then some none else none
  | _ => some none

/-- `getElementKey(element, index)`, line 110 -/
def getElementKey (element : Data) (index : Nat) : Option Units := (keyIn L element).map fun
  | some key => escape key
  | none => Prim.digitUnits 36 index

/-- `cloneAndReplaceKey(oldElement, newKey)`, line 90: a new element, whose `props` is the very object that the old one has. Nothing is said when that is an Array, a function or no object. -/
def cloneAndReplaceKey (oldElement : Data) (newKey : Units) : Option Data := match oldElement with
  | .object ps => match get ps (named u%"props") with
    | .object props => some (elementOf L (get ps (named u%"type")) (.val (.str (.ofUnits newKey))) props)
    | _ => none
  | _ => none

/-! ## Going through the children -/

-- `portal` is `Symbol.for("react.portal")`
variable (portal : Ref)

/-- Line 182: a child that counts, with its name. -/
def found (nameSoFar : Units) (child : Data) : Option (List (Data × Units)) :=
  if nameSoFar = [] then (getElementKey L child 0).map fun key => [(child, ("." : Units) ++ key)] else some [(child, nameSoFar)]

mutual
/-- `mapIntoArray(children, array, escapedPrefix, nameSoFar, callback)`, line 147, as far as it goes through the children: those that count, each with its name. React calls the function of the page as
soon as it comes to a child. Here they are all found first. That makes no difference, since the function doesn't change them, and since nothing is said when an error ends the way through them. -/
def childrenOf (nameSoFar : Units) : Data → Option (List (Data × Units))
  -- line 149: the function gets *null* in the place of *undefined* and a Boolean
  | .val .undefined | .val .null | .val (.bool _) => found L nameSoFar (.val .null)
  -- line 161 and 246: an element or a portal, and otherwise an error
  | .object ps => if isMarked L.element ps || isMarked portal ps then found L nameSoFar (.object ps) else none
  | .list ds => childrenIn (if nameSoFar = [] then "." else nameSoFar ++ (":" : Units)) 0 ds
  -- a function and a Symbol don't count, and throw no error
  | .val (.obj r) => if L.isFunction r then some [] else none
  | .val (.sym _) => some []
  | .val v => found L nameSoFar (.val v)
  | .content _ => none
/-- The elements of an Array, line 211, from the one with the number `i` on. -/
def childrenIn (nextNamePrefix : Units) (i : Nat) : List Data → Option (List (Data × Units))
  | [] => some []
  | d :: ds => do return (← childrenOf (nextNamePrefix ++ (← getElementKey L d i)) d) ++ (← childrenIn nextNamePrefix (i + 1) ds)
end

/-- Line 191 to 205: what goes into `array` for a value that isn't an Array, and that the function has returned for `child`, whose name is `childKey`. -/
def push (escapedPrefix : Units) (child : Data) (childKey : Units) : Data → Option (List Data)
  | .val .undefined | .val .null => some []
  | mapped => do
    if !(← isValidElement L mapped) then return [mapped]
    let own := match ← keyIn L mapped with
      | some key => if keyIn L child = some (some key) then [] else moreSlashes key ++ ("/" : Units)
      | none => []
    return [← cloneAndReplaceKey L mapped (escapedPrefix ++ own ++ childKey)]

/-- Line 180 to 205: what goes into `array` when the function has returned `mapped`. An Array is gone through in the same way, and there each child stays what it is. -/
def given (child : Data) (childKey : Units) (mapped : Data) : Option (List Data) := match mapped with
  | .list _ => do
    let inside ← (← childrenOf L portal [] mapped).mapM fun (c, name) => push L (moreSlashes childKey ++ ("/" : Units)) c name c
    return inside.flatten
  | _ => push L [] child childKey mapped

/-! ## What a page calls -/

section
variable {W : Type}

/-- `mapChildren(children, func, context)`, line 256, which is `Children.map`. `func` gets a child and its number. It can change what the page has (`W`), but none of the data here: not the children,
and not what it has returned. -/
def mapChildren (children : Data) (func : (child : Data) → (index : Nat) → StateT W Option Data) : StateT W Option Data := match children with
  | .val .undefined | .val .null => return children
  | _ => do
    let all ← (← childrenOf L portal [] children).zipIdx.mapM fun ((child, childKey), index) => do given L portal child childKey (← func child index)
    return .list all.flatten

/-- `Children.forEach`, line 356 -/
def forEach (children : Data) (forEachFunc : (child : Data) → (index : Nat) → StateT W Option Data) : StateT W Option Data := do
  let _ ← mapChildren L portal children fun child index => do
    let _ ← forEachFunc child index
    return .val .undefined
  return .val .undefined

/-- `Children.count`, line 365 -/
def count (children : Data) : Option Nat := (mapChildren L portal children (fun _ _ n => some (.val .undefined, n + 1)) 0).map (·.2)

/-- `Children.toArray`, line 372 -/
def toArray (children : Data) : Option Data := (mapChildren L portal children (fun child _ => pure child) ()).map fun
  | (.list ds, _) => .list ds
  | _ => .list []

/-- `Children.only`, line 379 -/
def only (children : Data) : Option Data := do if ← isValidElement L children then return children else none

end

end

end ReactDom.Children
