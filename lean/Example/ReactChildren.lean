import Example.ReactElements
import Example.ReactUpdates
import ReactDom.ChildrenRight

/-!
# Children that React maps

What `Children.map` and `Children.toArray` give for some children, and which keys: `theorem map_right`, `map_flat` and `map_keys` of `ReactDom.Children` say it for all of them, and three components
show how `map_keys` is used. Then come children for which React makes the same key twice, although no two in an Array have the same one. The conditions of `map_keys` leave these out. And there are
wrong versions, which the theorems refuse (spec 031 FR7, DEC-10).
-/

namespace Example.ReactChildren

open ReactDom ReactDom.Elements ReactDom.Children EcmaEngine Facts.Pieces Example.ReactElements

def portal : Ecma.Ref := 3

/-- `<b key={key}>{key}</b>` and `<i/>` -/
def b (key : String) : Data := ((Elements.jsx loaded [text "b", object [("children", text key)], text key]).getD null)
def i : Data := (Elements.jsx loaded [text "i", object []]).getD null
/-- What `createPortal` of React DOM makes. -/
def portalWith (key : String) : Data := object [("$$typeof", .val (.sym portal)), ("key", text key), ("children", null), ("containerInfo", null), ("implementation", null)]

/-- The Array that `Children.map` returns for a function that changes nothing. -/
def map (children : List Data) (f : Data → Data) : List Data := match mapChildren loaded portal (.list children) (fun child _ => pure (f child)) () with
  | some (.list ds, _) => ds
  | _ => []
def toArray (children : List Data) : List Data := match Children.toArray loaded portal (.list children) with
  | some (.list ds) => ds
  | _ => []
/-- The keys of its elements and portals. -/
def keys (ds : List Data) : List String := (keysOf loaded ds).map Facts.Source.toText
def hasKey (key : String) (child : Data) : Bool := keyIn loaded child == some (some (key : Units))

/-! ## What the function gets -/

/-- A page that writes down what its function gets has each child that counts in the end, once and in their order, with the numbers 0, 1, 2, … -/
example {L : Loaded} {portal : Ecma.Ref} {children result : Data} {answer : Data → Nat → Data} {log : List (Data × Nat)} (some_ : isNothing children = false)
    (h : mapChildren L portal children (fun child index (log : List (Data × Nat)) => some (answer child index, log ++ [(child, index)])) [] = some (result, log)) :
    log = (counting children).zipIdx := by
  obtain ⟨_, _, ran, _⟩ := map_right some_ h
  have all : ∀ (cs : List (Data × Nat)) (log : List (Data × Nat)), ∃ ds,
      cs.mapM (m := StateT (List (Data × Nat)) Option) (fun (child, index) log => some (answer child index, log ++ [(child, index)])) log = some (ds, log ++ cs) := by
    intro cs
    induction cs with
    | nil => exact fun log => ⟨[], by rw [List.append_nil]; rfl⟩
    | cons c cs ih =>
      intro log
      obtain ⟨ds, h⟩ := ih (log ++ [c])
      exact ⟨answer c.1 c.2 :: ds, by rw [mapM_first (b := answer c.1 c.2) (s' := log ++ [c]) rfl, h, List.append_assoc]; rfl⟩
  obtain ⟨ds, h⟩ := all (counting children).zipIdx []
  exact (Prod.mk.inj (Option.some.inj (ran.symm.trans h))).2

def written (children : List Data) : List String := match mapChildren loaded portal (.list children) (fun child index log => some (child, log ++ [s!"{said child} {index}"])) [] with
  | some (_, log) => log
  | none => []
#guard written [null, text "a", .val (.bool true), .list [text "b", .list []], .val (.obj 10), number 0] = ["null 0", "'a' 1", "null 2", "'b' 3", "0 4"]
-- Wrong statements: the function isn't called for nothing, or it gets the place in the Array.
#guard written [null, text "a"] ≠ ["'a' 0"]
#guard written [.list [text "a", text "b"], text "c"] ≠ ["'a' 0", "'b' 1", "'c' 1"]

/-! ## What comes back -/

#guard (map [text "a", text "b"] fun d => .list [d, null, .list [number 1]]).map said = ["'a'", "1", "'b'", "1"]
-- A Boolean is in the list when the function returns it alone, and isn't when it's in an Array. React's documentation says of both that it is there.
#guard (map [text "a"] fun _ => .val (.bool true)).map said = ["true"]
#guard (map [text "a"] fun _ => .list [.val (.bool true)]).map said = []
#guard (toArray [null, text "a", .val (.bool true), undefined]).map said = ["'a'"]
/-- An element that a page has made by hand, with more than React gives one: `{...<i ref={7}/>, ref: 9, more: 1}` -/
def byHand : Data := match Elements.jsx loaded [text "i", object [("ref", number 7)]] with
  | some (.object ps) => .object (put (put ps (named u%"ref") (number 9)) (named u%"more") (number 1))
  | _ => null
#guard said byHand = "{$$typeof: ?, type: 'i', key: null, ref: 9, props: {ref: 7}, more: 1}"
-- Only its type and its properties stay, and so its `ref` is the one in these again.
#guard (toArray [byHand]).map said = ["<'i' key='.0' ref=7 {ref: 7}>"]
#guard count loaded portal (.list [null, text "a", .list [text "b"]]) = some 3
#guard count loaded portal null = some 0
-- Wrong statements: an Array stays one, *null* stays in the list, nothing isn't counted, and an Array is one child.
#guard (map [text "a"] fun d => .list [d, d]).map said ≠ ["['a', 'a']"]
#guard (toArray [null, text "a"]).map said ≠ ["null", "'a'"]
#guard count loaded portal (.list [null, text "a"]) ≠ some 1
#guard count loaded portal (.list [.list [text "a", text "b"]]) ≠ some 1

/-! ## Keys -/

-- the way to a child through the Arrays, and then its key behind `$`, or its place
#guard keys (toArray [.list [b "a=b:c", i], .list [.list [i]], b "0"]) = [".0:$a=0b=2c", ".0:1", ".1:0:0", ".$0"]
-- a key that the function gives stands in front, and one more `/` stands where it has some
#guard keys (map [b "a", i] fun _ => b "x//y") = ["x///y/.$a", "x///y/.1"]
#guard keys (map [b "a/"] fun d => .list [d, i]) = [".$a///.$a/", ".$a///.1"]
-- the key of the child is no other key
#guard keys (map [b "a"] id) = [".$a"]

/-- Wrong: a `toArray` that leaves the elements without a key. No two of them have the same one then. But `toArray_keys` and `toArray_right` say of each element that it has one. -/
def keyless (children : List Data) : List Data := (toArray children).map fun
  | .object ps => .object (if isMarked loaded.element ps then put ps (named u%"key") null else ps)
  | d => d
#guard (keyless [i, i]).map said = ["<'i' {}>", "<'i' {}>"]
#guard (elementKeys loaded (keyless [i, i])).Nodup
example : ¬ KeysDiffer loaded (keyless [i, i]) := fun h => by
  obtain ⟨_, key⟩ := h.1 ((keyless [i, i]).headD null) List.mem_cons_self rfl
  cases key
example : ¬ ∀ d ∈ keyless [i, i], isValidElement loaded d = some true → ∃ type key props, IsElement loaded type (.val (.str key)) props d := fun h => by
  obtain ⟨_, _, _, is⟩ := h ((keyless [i, i]).headD null) List.mem_cons_self rfl
  cases is

/-- Wrong: `=` stays, so `:` and `=2` get the same name. -/
def escapeColon (key : Units) : Units := ("$" : Units) ++ key.flatMap fun u => if u = 0x3A then ("=2" : Units) else [u]
#guard escapeColon ":" = escapeColon "=2"
#guard keys (toArray [b ":", b "=2"]) = [".$=2", ".$=02"]
/-- Wrong: without `$` the key `1` is the same as the second place. -/
def escapeNothing (key : Units) : Units := key
#guard escapeNothing "1" = Ecma.Machine.Prim.digitUnits 36 1
#guard keys (toArray [b "1", i]) = [".$1", ".1"]

/-! ## Three components

For all their children the elements in what they return have keys that are different from each other, when no two children in an Array have the same one. -/

/-- `Children.map(children, (child) => <li>{child}</li>)` -/
example {L : Loaded} {portal : Ecma.Ref} {children : Data} {list : List Data} (distinct : isDistinct L children = true)
    (h : mapChildren L portal children (fun child _ _ => (Elements.jsx L [text "li", object [("children", child)]]).map (·, ())) () = some (.list list, ())) : KeysDiffer L list := by
  obtain ⟨_, _, ran, _⟩ := map_right (not_nothing h) h
  refine map_keys_one h ran distinct (calls_each ran fun _ child _ _ returned _ call => ?_)
  cases (show some (elementOf L (text "li") null [(.ofUnits ("children" : Units), child)], ()) = some (returned, _) from call)
  exact ⟨nofun, fun k _ hk => by cases hk⟩

/-- `Children.map(xs, (_, index) => cloneElement(xs[index], { className: "item" }))`, where `xs` comes from `Children.toArray`. It returns a clone of its child, with the same key, only because each
call gets the number of its child. So the conditions of the theorems speak of these calls, and of no other ones. -/
example {L : Loaded} {portal : Ecma.Ref} {children : Data} {xs list : List Data} (array : Children.toArray L portal children = some (.list xs)) (distinct : isDistinct L (.list xs) = true)
    (h : mapChildren L portal (.list xs) (fun _ index _ => (Elements.cloneElement L [xs.getD index null, object [("className", text "item")]]).map (·, ())) () = some (.list list, ())) :
    KeysDiffer L list := by
  obtain ⟨_, e, _, ones⟩ := toArray_right array
  cases e
  obtain ⟨_, _, ran, _⟩ := map_right (not_nothing h) h
  refine map_keys_one h ran distinct (calls_each ran fun index child at_ _ d _ call => ?_)
  rw [counting_ones fun d hd => (ones d hd).1] at at_
  obtain ⟨_, clone, e⟩ := Option.map_eq_some_iff.1 call
  cases e
  rw [List.getD_eq_getElem?_getD, at_] at clone
  obtain ⟨_, _, e, is⟩ := cloneElement_keeps L clone fun _ e => by cases e; rfl
  cases e
  cases is
  exact ⟨nofun, fun _ _ hk => hk⟩

/-- `Children.map(children, (child) => [child, <i/>])`, with something behind each child. No key may have `/.` in it here. -/
example {L : Loaded} {portal : Ecma.Ref} {children : Data} {list : List Data} (distinct : isDistinct L children = true) (plain : ∀ k ∈ keysOf L (counting children), ¬ ("/." : Units) <:+: k)
    (h : mapChildren L portal children (fun child _ _ => (Elements.jsx L [text "i", object []]).map fun i => (.list [child, i], ())) () = some (.list list, ())) : KeysDiffer L list := by
  obtain ⟨_, _, ran, _⟩ := map_right (not_nothing h) h
  refine map_keys h ran distinct plain (calls_each ran fun index child at_ _ returned _ call => ?_)
  have one := List.mem_of_getElem? at_
  cases (show some (Data.list [child, elementOf L (text "i") null []], ()) = some (returned, _) from call)
  refine ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true ?_, Bool.and_eq_true_iff.2 ⟨?_, rfl⟩⟩, fun _ h => by cases h⟩
  · rw [keysOf_cons]
    show ((keyIn L child).join.toList ++ []).Nodup
    cases (keyIn L child).join with
    | none => exact List.nodup_nil
    | some k => exact nodup_one k
  · cases child with
    | list ds => exact absurd rfl ((counting_are children _ one).1 ds)
    | _ => rfl

/-! ## Two children with the same key

In each of these, no two children of an Array have the same key, and React makes the same one for both. -/

/-- `child => child.key === key ? [<i/>] : child`. It gives no key of its own. -/
def opened (key : String) (child : Data) : Data := if hasKey key child then .list [i] else child

-- 1. A key with `/.` in it can be what React puts together for something inside of another child. Here React has made every key: `.0/.0` is that of an element that came back in an Array.
def madeByReact : List Data := toArray [i] ++ map [text "x"] fun _ => .list [i]
#guard isDistinct loaded (.list madeByReact) && keys madeByReact == [".0", ".0/.0"]
#guard keys (map madeByReact (opened ".0")) = [".$.0/.0", ".$.0/.0"]

-- 2. The same with a key that a page has written. Without the point nothing happens.
#guard isDistinct loaded (.list [b "a", b "a/.0"]) && ("/." : Units) <:+: ("a/.0" : Units)
#guard keys (map [b "a", b "a/.0"] (opened "a")) = [".$a/.0", ".$a/.0"]
#guard keys (map [b "a", b "a/0"] (opened "a")) = [".$a/.0", ".$a/0"]

-- 3. A key of its own that begins with a point can be the name of another child: `child => child === "x" ? <b key=".1"/> : [<i/>]`
#guard keys (map [text "x", text "y"] fun d => if said d = "'x'" then b ".1" else .list [i]) = [".1/.0", ".1/.0"]
#guard keys (map [text "x", text "y"] fun d => if said d = "'x'" then b "1" else .list [i]) = ["1/.0", ".1/.0"]
-- `toArray` gives such keys. So here, too, React has made every key: `child => child === "x" ? Children.toArray([<i/>, <i/>])[1] : [<i/>]`
#guard keys (map [text "x", text "y"] fun d => if said d = "'x'" then (toArray [i, i]).getD 1 null else .list [i]) = [".1/.0", ".1/.0"]

-- 4. A portal keeps its key, whatever Array it was in, and elements don't. So `map_keys` speaks of elements only.
#guard isDistinct loaded (.list [.list [portalWith "x"], .list [portalWith "x"]])
#guard keys (toArray [.list [portalWith "x"], .list [portalWith "x"]]) = ["x", "x"]
#guard keys (toArray [.list [b "x"], .list [b "x"]]) = [".0:$x", ".1:$x"]

/-- What is on the page when children with these keys go through `opened`, in one render after the other. -/
def page (renders : List (List String)) : String := (ReactUpdates.last (renders.filterMap fun ks => (nodeOf loaded (.list (map (ks.map b) (opened "a")))).bind treeOf)).2

-- The two are one for React in the next render, and then one of them stays on the page: there is no child `a` any more, and its `<i>` is still there.
#guard page [["x", "a", "a/.0"]] = "<b>x</b><i></i><b>a/.0</b>"
#guard page [["x", "a", "a/.0"], ["y", "a/.0"]] = "<i></i><b>y</b><b>a/.0</b>"
#guard page [["y", "a/.0"]] = "<b>y</b><b>a/.0</b>"
-- with another key it goes
#guard page [["x", "a", "a/0"], ["y", "a/0"]] = "<b>y</b><b>a/0</b>"

end Example.ReactChildren
