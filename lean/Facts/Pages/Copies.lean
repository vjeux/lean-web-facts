import Facts.Pages.Waiting
import Std.Data.HashMap

/-!
# Copies of a page's states

A copy of a state has the cells that something leads to, numbered in the order in which they are reached. So two states that differ in addresses and garbage alone have the same
copy. Nearly all of these cells were there before the script: the global object, `Array.prototype`, the interfaces of DOM. They are the *ground*. They keep their numbers in every
copy, and a copy says of them only which are different now. So a copy takes as long as what a script changes, and not as long as everything there is. Nothing here is trusted
(spec 030 FR13).
-/

namespace Facts.Certify

open Ecma Ecma.Machine EcmaEngine

/-- Where the Symbols of unknowns begin: no store has as many cells. -/
def base : Nat := 2 ^ 40

/-- Where those of terms begin. -/
def termBase : Nat := 2 ^ 41

/-! ## Cells -/

/-- The addresses in a cell. -/
def refsOfCell (c : Cell) : List Ref :=
  c.fields.flatMap (fun p => p.2.refs) ++ c.elems.toList.flatMap Val.refs ++ c.props.toList.flatMap (fun p => p.1.val.refs ++ p.2.refs) ++
    c.bindings.toList.flatMap (fun p => p.2.refs) ++ c.suspended.flatMap Frame.refs

/-- A cell with these parts. -/
def cellOf (kind : Name) (fields : List (Name × Val sorts)) (elems : List (Val sorts)) (props : List (Key sorts × Property sorts)) (bindings : List (Text × Binding sorts))
    (suspended : List (Frame sorts)) : Cell :=
  let elems := Row.ofList elems
  { kind, fields, before := elems.before, last := elems.last, props := props.foldl (fun ps p => ps.set p.1 p.2) .empty
    bindings := bindings.foldl (fun ps p => ps.set p.1 p.2) .empty, suspended }

/-- A store with these cells. -/
def storeOf (cells : List Cell) : EcmaEngine.Store := cells.foldl (fun (σ : EcmaEngine.Store) c => (σ.add c).2) (.of (n := 0) (.of .leaf))

section
/-! ### Other addresses -/

variable (f : Nat → Nat)

partial def movedVal : Val sorts → Val sorts
  | .sym r => if (r : Nat) < base then .sym (f r) else .sym r
  | .obj r => .obj (f r)
  | .list r => .list (f r)
  | .record r => .record (f r)
  | .node t n => .node (f t) n
  | .completion t v w => .completion t (movedVal v) (movedVal w)
  | .closure a vs => .closure a (vs.map movedVal)
  | .rest vs => .rest (vs.map movedVal)
  | .prop o k => .prop (f o) (movedVal k)
  | v => v

def movedLanguage (v : LanguageValue sorts) : LanguageValue sorts := (movedVal f v.val).language?.getD v

def movedFrame : Frame sorts → Frame sorts
  | .alg id pc L d => .alg id pc (L.map (movedVal f)) d
  | .resumed c d => .resumed (f c) d

def movedCell (c : Cell) : Cell :=
  let key : Key sorts → Key sorts := fun
    | .sym r => .sym (f r)
    | k => k
  let property : Property sorts → Property sorts := fun
    | .data v w e d => .data (movedLanguage f v) w e d
    | .accessor g s e d => .accessor (movedLanguage f g) (movedLanguage f s) e d
  let binding : Binding sorts → Binding sorts := fun
    | .direct v m s d => .direct (movedLanguage f v) m s d
    | .indirect m x => .indirect (movedVal f m) x
    | b => b
  cellOf c.kind (c.fields.map fun p => (p.1, movedVal f p.2)) (c.elems.toList.map (movedVal f)) (c.props.toList.map fun p => (key p.1, property p.2))
    (c.bindings.toList.map fun p => (p.1, binding p.2)) (c.suspended.map (movedFrame f))

end

/-! ### What is different -/

/-- The keys at which two maps have another value, where `key` says of each place in them which key it is, as `a * place + b`. What is the same object in memory is not looked at. -/
unsafe def differAt (n : Nat) (s t : Cells Cell) (a b : Nat) (found : Array Nat) : Array Nat :=
  if b ≥ n || ptrEq s t then found else match s, t with
    | .node v l r, .node w l' r' =>
      let found := if ptrEq v w then found else found.push b
      differAt n r r' (2 * a) (2 * a + b) (differAt n l l' (2 * a) (a + b) found)
    | _, _ => all a b found
where
  /-- every key from here on -/
  all (a b : Nat) (found : Array Nat) : Array Nat := if b ≥ n then found else all (2 * a) (2 * a + b) (all (2 * a) (a + b) (found.push b))

unsafe def differUnsafe (σ τ : EcmaEngine.Store) : Array Nat := differAt σ.size (unsafeCast σ.cells) (unsafeCast τ.cells) 1 0 #[]

/-- The addresses in a store at which another one may have another cell. Compiled code finds them without a look at the rest. It is `opaque`, so no proof can say anything of what it
gives: a certificate that is made with a wrong answer is refused like any other. -/
@[implemented_by differUnsafe]
opaque differ (σ τ : EcmaEngine.Store) : Array Nat

/-! ## The ground -/

/-- The cells that can be reached, in the order in which they are, and the number of each. `none` where a cell is not reached. -/
partial def reach (σ : EcmaEngine.Store) (roots : List Ref) : Array Nat × Array (Option Nat) := Id.run do
  let mut order : Array Nat := #[]
  let mut number : Array (Option Nat) := .replicate σ.size none
  let add := fun (order : Array Nat) (number : Array (Option Nat)) (rs : List Ref) => Id.run do
    let mut order := order
    let mut number := number
    for r in rs do
      let r : Nat := r
      if number[r]? == some none then
        number := number.set! r (some order.size)
        order := order.push r
    return (order, number)
  (order, number) := add order number roots
  let mut i := 0
  while i < order.size do
    if let some c := σ.cell? order[i]! then (order, number) := add order number (refsOfCell c)
    i := i + 1
  return (order, number)

/-- The cells that were there before the script, and where they are in the page. -/
structure Grounded where
  ground : Exact.Ground
  inPage : ground.Place

def groundOf (σ : EcmaEngine.Store) (roots : List Ref) : Option Grounded := do
  let (order, number) := reach σ roots
  let ground ← Exact.Ground.of (storeOf ((order.toList.filterMap σ.cell?).map (movedCell fun r => (number[r]?.join).getD r)))
  return { ground, inPage := ← ground.placed ⟨order, number.map fun i => i.getD order.size⟩ σ }

/-! ## States -/

variable {p : EcmaEngine.Profile}

/-- How what the host of a page keeps is copied. -/
structure Copies (W : Watch p) where
  /-- the values in it -/
  values : W.Kept → List (Val sorts)
  /-- the same with others in their places, where nothing has been logged -/
  withValues : List (Val sorts) → W.Kept → W.Kept
  /-- a number for all else that it has -/
  rest : W.Kept → UInt64
  /-- what the host of a run with unknowns would keep in the place of the page's host -/
  taken : W.page.H.State → W.Kept

variable {W : Watch p}

/-- The page as a state. -/
def ofConf (C : Copies W) (c : W.Conf) : W.State := ⟨c.frames, c.context, c.agent, c.store, C.taken c.host⟩

/-- A run with unknowns as a state. -/
def ofSmall {K : Knowledge sorts} {agent : Ref} (c : W.Small K agent) : W.State := ⟨c.frames, c.context, c.agent, c.store, c.host⟩

/-- Everything that leads to a cell but for the cells themselves. -/
def rootsOf (C : Copies W) (a : W.State) : List Ref := a.frames.flatMap Frame.refs ++ a.context ++ a.agent :: (C.values a.host).flatMap Val.refs

/-- A copy of a state. -/
structure Copy (W : Watch p) where
  state : W.State
  /-- The cells of the ground that are different, by number. The other cells of the state come after the ground. -/
  changed : Array Nat
  /-- Where these are in the state that was copied. -/
  table : Exact.Table

/-- The copy of a state. `here` says where the ground is in it. -/
def copy (C : Copies W) {ground : Exact.Ground} (here : ground.Place) (a : W.State) : Copy W := Id.run do
  let σ := a.store
  let n := ground.store.size
  let m := here.store.size
  -- the number of a cell of the ground
  let known := fun (r : Nat) => if r < m && here.number r < n then some (here.number r) else none
  let changed := ((differ here.store σ).filterMap fun r => (known r).map (·, r)).qsort fun a b => a.1 < b.1
  -- the other cells, in the order in which they are reached
  let mut order : Array Nat := #[]
  let mut number : Std.HashMap Nat Nat := {}
  let mut todo : List Ref := rootsOf C a ++ changed.toList.flatMap fun (_, r) => ((σ.cell? r).map refsOfCell).getD []
  let mut i := 0
  repeat
    for r in todo do
      let r : Nat := r
      if r < σ.size && (known r).isNone && !number.contains r then
        number := number.insert r (n + order.size)
        order := order.push r
    let some r := order[i]? | break
    todo := ((σ.cell? r).map refsOfCell).getD []
    i := i + 1
  let f := fun (r : Nat) => (known r <|> number[r]?).getD r
  let mut τ := ground.store
  let mut different : Array Nat := #[]
  for (j, r) in changed do
    if let some c := σ.cell? r then
      let c := movedCell f c
      if decide (ground.store.cell? j ≠ some c) then
        τ := τ.change (fun _ => c) j
        different := different.push j
  for r in order do
    if let some c := σ.cell? r then τ := (τ.add (movedCell f c)).2
  let back := order.zipIdx.foldl (fun (back : Array Nat) (r, i) => back.set! (r - m) i) (Array.replicate (σ.size - m) order.size)
  return {
    state := { frames := a.frames.map (movedFrame f), context := a.context.map f, agent := f a.agent, store := τ, host := C.withValues ((C.values a.host).map (movedVal f)) a.host }
    changed := different
    table := ⟨order.map (· - m), back⟩ }

/-- The numbers of the cells in a copy that aren't as in the ground. -/
def Copy.own (x : Copy W) (ground : Exact.Ground) : Array Nat := x.changed ++ Array.range' ground.store.size (x.state.store.size - ground.store.size)

/-! ## What is in a state -/

/-- The unknown that a value is, by the number of its Symbol or of its mark. -/
def unknownNumber? : Val sorts → Option Nat
  | .sym r => some r
  | .real x => marked x
  | _ => none

/-- What is in some states: their Numbers, Strings and integers, known or not, in their order; the values that are compared as they are; and a number that stands for everything else. -/
structure Content where
  scalars : Array (Val sorts) := #[]
  fixed : Array (Val sorts) := #[]
  rest : UInt64 := 0
deriving Inhabited

namespace Content

def tag (c : Content) (n : Nat) : Content := { c with rest := mixHash c.rest (hash n) }

/-- With one more value. `isText` says which unknowns are Strings. -/
partial def add (isText : Ref → Bool) (c : Content) : Val sorts → Content
  | v@(.num _) => { c.tag 1 with scalars := c.scalars.push v }
  | v@(.str _) => { c.tag 2 with scalars := c.scalars.push v }
  | v@(.sym r) => if (r : Nat) < base then (c.tag 3).tag r else { c.tag (if isText r then 2 else 1) with scalars := c.scalars.push v }
  | .undefined => c.tag 4
  | .null => c.tag 5
  | .bool b => c.tag (if b then 6 else 7)
  | .obj r => (c.tag 8).tag r
  | .list r => (c.tag 9).tag r
  | .record r => (c.tag 10).tag r
  | .enum e => (c.tag 11).tag e
  | .alg a => (c.tag 12).tag a
  | .completion t v w => (((c.tag 13).tag t).add isText v).add isText w
  | .closure a vs => vs.foldl (add isText) (((c.tag 14).tag a).tag vs.length)
  | .rest vs => vs.foldl (add isText) ((c.tag 15).tag vs.length)
  | .node t n => ((c.tag 16).tag t).tag (match n with | .node id .. => id | _ => 0)
  | .absent => c.tag 17
  | v@(.math (.int _)) => { c.tag 19 with scalars := c.scalars.push v }
  | v@(.real x) => if (marked x).isSome then { c.tag 19 with scalars := c.scalars.push v } else { c.tag 18 with fixed := c.fixed.push v }
  | v => { c.tag 18 with fixed := c.fixed.push v }

def addFrame (isText : Ref → Bool) (c : Content) : Frame sorts → Content
  | .alg id pc L d => L.foldl (add isText) ((((c.tag id).tag pc).tag d).tag L.size)
  | .resumed r d => (c.tag r).tag d

def addKey (c : Content) : Key sorts → Content
  | .str s => c.tag (strHash s)
  | .sym r => c.tag r

def addCell (isText : Ref → Bool) (c : Content) (x : Cell) : Content := Id.run do
  let mut c := c.tag x.kind
  for (f, v) in x.fields do c := (c.tag f).add isText v
  for v in x.elems.toList do c := (c.tag 1).add isText v
  for (k, v) in x.props.toList do
    c := (c.tag 2).addKey k
    match v with
    | .data v w e d => c := (c.tag (w.toNat + 2 * e.toNat + 4 * d.toNat)).add isText v.val
    | .accessor g s e d => c := ((c.tag (8 + 2 * e.toNat + 4 * d.toNat)).add isText g.val).add isText s.val
  for (k, v) in x.bindings.toList do
    c := (c.tag 3).tag (strHash k)
    match v with
    | .direct v m s d => c := (c.tag (m.toNat + 2 * s.toNat + 4 * d.toNat)).add isText v.val
    | .uninitialized m s d => c := c.tag (8 + m.toNat + 2 * s.toNat + 4 * d.toNat)
    | .indirect m x => c := ((c.tag 16).add isText m).tag (strHash x)
  for f in x.suspended do c := c.addFrame isText f
  return c

def addCopy (C : Copies W) (ground : Exact.Ground) (isText : Ref → Bool) (c : Content) (x : Copy W) : Content := Id.run do
  let a := x.state
  let mut c := c.tag a.agent
  for r in a.context do c := c.tag r
  for f in a.frames do c := c.addFrame isText f
  for v in C.values a.host do c := c.add isText v
  c := { c with rest := mixHash c.rest (C.rest a.host) }
  for i in x.own ground do
    if let some y := a.store.cell? i then c := (c.tag i).addCell isText y
  return c

end Content

/-! ## Other Numbers, Strings and integers in a state

The same walk as that of `Content.addCopy`, with the place of the next one of them. -/

/-- What takes the place of the Numbers, Strings and integers, by their places. -/
abbrev Put := StateM Nat

section
variable (g : Nat → Option (Val sorts))

def putScalar (v : Val sorts) : Put (Val sorts) := modifyGet fun i => ((g i).getD v, i + 1)

partial def putVal : Val sorts → Put (Val sorts)
  | v@(.num _) | v@(.str _) | v@(.math (.int _)) => putScalar g v
  | v@(.real x) => if (marked x).isSome then putScalar g v else pure v
  | v@(.sym r) => if (r : Nat) < base then pure v else putScalar g v
  | .completion t v w => return .completion t (← putVal v) (← putVal w)
  | .closure a vs => return .closure a (← vs.mapM putVal)
  | .rest vs => return .rest (← vs.mapM putVal)
  | v => pure v

def putLanguage (v : LanguageValue sorts) : Put (LanguageValue sorts) := return ((← putVal g v.val).language?).getD v

def putFrame : Frame sorts → Put (Frame sorts)
  | .alg id pc L d => return .alg id pc (← L.mapM (putVal g)) d
  | f => pure f

def putCell (c : Cell) : Put Cell := do
  let fields ← c.fields.mapM fun p => return (p.1, ← putVal g p.2)
  let elems ← c.elems.toList.mapM (putVal g)
  let props ← c.props.toList.mapM fun (k, v) => match v with
    | .data v w e d => return (k, .data (← putLanguage g v) w e d)
    | .accessor a b e d => return (k, .accessor (← putLanguage g a) (← putLanguage g b) e d)
  let bindings ← c.bindings.toList.mapM fun (k, v) => match v with
    | .direct v m s d => return (k, .direct (← putLanguage g v) m s d)
    | .indirect m x => return (k, .indirect (← putVal g m) x)
    | b => return (k, b)
  return cellOf c.kind fields elems props bindings (← c.suspended.mapM (putFrame g))

def putCopy (C : Copies W) (ground : Exact.Ground) (x : Copy W) : Put (Copy W) := do
  let frames ← x.state.frames.mapM (putFrame g)
  let host := C.withValues (← (C.values x.state.host).mapM (putVal g)) x.state.host
  let mut σ := x.state.store
  for i in x.own ground do
    if let some c := σ.cell? i then
      let c ← putCell g c
      σ := σ.change (fun _ => c) i
  return { x with state := { x.state with frames, store := σ, host } }

end

end Facts.Certify
