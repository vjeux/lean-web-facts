import ReactDom.Update

/-!
# What the DOM does when it's asked

`Op.on` is what each operation of `Update.lean` does to a page, as the DOM standard says it for the elements that are described. Where the DOM throws an error, it gives nothing. So a theorem that some
operations come to an end also says that none of them throws.

One thing that the DOM looks at isn't in `Op.on`: that no node comes into itself. `Op.isAllowed` says it, and `Runs` asks for both.
-/

namespace ReactDom.Page

/-- What a node is. `own` are nodes that have no number: what was there before React came, or the text that `textContent = …` has made. They stand before all other children. -/
inductive What where
  | text (content : Units)
  /-- `<!-- -->`, which a server writes between two texts -/
  | comment
  | element (tag : Units) (attributes : List Attribute) (own : List Node) (children : List Nat)

structure Cell where
  parent : Option Nat
  what : What

/-- The nodes by their numbers. -/
abbrev Dom := Nat → Option Cell

def Dom.set (d : Dom) (n : Nat) (c : Cell) : Dom := fun m => if m = n then some c else d m

/-- `n` before another one, or at the end. -/
def insertAt (before : Option Nat) (n : Nat) (ns : List Nat) : Option (List Nat) :=
  match before with
  | none => some (ns ++ [n])
  | some b => if b ∈ ns then some (ns.takeWhile (· != b) ++ n :: ns.dropWhile (· != b)) else none

/-- A node leaves the one that it's in. -/
def Dom.detach (d : Dom) (n : Nat) : Option Dom :=
  match d n with
  | none => none
  | some ⟨none, _⟩ => some d
  | some ⟨some p, what⟩ => match d p with
    | some ⟨above, .element tag attributes own children⟩ =>
      if n ∈ children then some ((d.set p ⟨above, .element tag attributes own (children.erase n)⟩).set n ⟨none, what⟩) else none
    | _ => none

/-- `parent.insertBefore(n, before)`, and `parent.appendChild(n)` when there is no `before`. -/
def Dom.insert (d : Dom) (parent n : Nat) (before : Option Nat) : Option Dom :=
  match d.detach n with
  | none => none
  | some d => match d n, d parent with
    | some ⟨_, what⟩, some ⟨above, .element tag attributes own children⟩ => match insertAt before n children with
      | some children => some ((d.set parent ⟨above, .element tag attributes own children⟩).set n ⟨some parent, what⟩)
      | none => none
    | _, _ => none

/-- Nodes that aren't in any other one afterwards. -/
def Dom.loose (d : Dom) (ns : List Nat) : Dom := fun m => if m ∈ ns then (d m).map fun c => { c with parent := none } else d m

def Op.on (op : Op) (d : Dom) : Option Dom :=
  match op with
  | .createElement n tag => if (d n).isNone then some (d.set n ⟨none, .element (tag.map small) [] [] []⟩) else none
  | .createText n s => if (d n).isNone then some (d.set n ⟨none, .text s⟩) else none
  | .append p n => d.insert p n none
  | .insertBefore p n b => d.insert p n (some b)
  | .remove p n => match d n with
    | some c => if c.parent = some p then d.detach n else none
    | none => none
  | .change n c => match d n with
    | some ⟨above, .element tag attributes own children⟩ => some (d.set n ⟨above, .element tag (c.on attributes) own children⟩)
    | _ => none
  | .content n s => match d n with
    | some ⟨above, .element tag attributes _ children⟩ => some ((d.loose children).set n ⟨above, .element tag attributes (textNode s) []⟩)
    | _ => none
  | .data n s => match d n with
    | some ⟨above, .text _⟩ => some (d.set n ⟨above, .text s⟩)
    | _ => none

/-- `a` is `n`, or a node that `n` is in. -/
inductive Above (d : Dom) (a : Nat) : Nat → Prop where
  | self : Above d a a
  | up {n p : Nat} {w : What} (h : d n = some ⟨some p, w⟩) (above : Above d a p) : Above d a n

def Op.isAllowed (d : Dom) : Op → Prop
  | .append p n | .insertBefore p n _ => ¬ Above d n p
  | _ => True

/-- The operations, one after the other, lead from one page to another one, and the DOM throws no error. -/
def Runs : List Op → Dom → Dom → Prop
  | [], d, d' => d = d'
  | op :: ops, d, d' => op.isAllowed d ∧ ∃ e, op.on d = some e ∧ Runs ops e d'

/-! ## What is on the page -/

mutual
/-- The page has this node at a number. The attributes can stand in another order. -/
inductive Has (d : Dom) : Nat → Node → Prop where
  | text {n : Nat} {above : Option Nat} {s : Units} (h : d n = some ⟨above, .text s⟩) : Has d n (.text s)
  | element {n : Nat} {above : Option Nat} {tag : Units} {as attributes : List Attribute} {own children : List Node} {ns : List Nat} (h : d n = some ⟨above, .element tag as own ns⟩)
    (same : as.Perm attributes) (all : HasAll d ns children) : Has d n (.element tag attributes (own ++ children))
inductive HasAll (d : Dom) : List Nat → List Node → Prop where
  | nil : HasAll d [] []
  | cons {n : Nat} {ns : List Nat} {node : Node} {nodes : List Node} (one : Has d n node) (all : HasAll d ns nodes) : HasAll d (n :: ns) (node :: nodes)
end

/-- What a node looks like, and all in it, for a page with fewer nodes inside each other than `room`. -/
def Dom.look (d : Dom) (room n : Nat) : Node :=
  match room, d n with
  | room + 1, some ⟨_, .element tag attributes own ns⟩ => .element tag attributes (own ++ ns.map (d.look room))
  | _, some ⟨_, .text s⟩ => .text s
  | _, _ => .text "?"

/-- The container, which has some nodes before React comes. -/
def container (before : List Node) : Dom := fun n => if n = 0 then some ⟨none, .element "div" [] before []⟩ else none

end ReactDom.Page
