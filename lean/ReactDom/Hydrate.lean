import ReactDom.Dom
import ReactDom.Parse

/-!
# What `hydrateRoot` of React DOM 19.3.1 does with the nodes that are there

`hydrateRoot` says what React has after it has taken over a page that a server has sent, what it asks of the DOM for that, and which difference it reports. Every later render is `Root.render`
(`Update.lean`). Beside each rule stands its line in `react-dom-client.production.js`.

React makes the fibers of a first render, and each of them takes the next node of the page in place of a new one (`Fiber.hydrate`). When one finds another node there than it needs, all of them are
given up, and React renders the tree as if nothing had been there. But it doesn't look at everything: not at attributes, not at what is in an element whose content is one text as long as the text is
the same, and at the top of the page not at elements that are there in addition. The page keeps those.

This is about the pages that `parse` gives. React has two more rules for elements that it doesn't give: a hidden `<input>` is passed over wherever it stands (line 16663 and 16727), and what is left
over in a `<button>` or a `<form>` is no difference (line 3075). And the trees have no components, so there is no `<Suspense>`, and only the root can give up.

`lake exe react-dom-check hydrate` holds this against React with random trees and random differences (spec 031 FR7).
-/

namespace ReactDom.Page

/-! ## The page before React comes -/

mutual
/-- How many nodes there are, with all that are inside. -/
def Item.size : Item → Nat
  | .text _ | .comment => 1
  | .element _ _ children => 1 + sizeOfAll children
def sizeOfAll : List Item → Nat
  | [] => 0
  | i :: is => i.size + sizeOfAll is
end

/-- The numbers of nodes beside each other. The parser makes the nodes in the order of the document, and `n` is the number of the first one. -/
def numbers (n : Nat) : List Item → List Nat
  | [] => []
  | i :: is => n :: numbers (n + i.size) is

mutual
/-- What the page has for a node with the number `n`, and for those inside. -/
def Item.cells (parent : Option Nat) (n : Nat) : Item → List Cell
  | .text s => [⟨parent, .text s⟩]
  | .comment => [⟨parent, .comment⟩]
  | .element tag attributes children => ⟨parent, .element tag attributes [] (numbers (n + 1) children)⟩ :: cellsOf (some n) (n + 1) children
def cellsOf (parent : Option Nat) (n : Nat) : List Item → List Cell
  | [] => []
  | i :: is => i.cells parent n ++ cellsOf parent (n + i.size) is
end

/-- The page with these nodes in its container. -/
def load (items : List Item) : Dom :=
  let cells := (Item.element "div" [] items).cells none 0
  fun n => cells[n]?

/-- What a node looks like, and all in it, for a page with fewer nodes inside each other than `room`. -/
def Dom.item (d : Dom) (room n : Nat) : Item := match room, d n with
  | room + 1, some ⟨_, .element tag attributes own children⟩ => .element tag attributes (own.map Node.item ++ children.map (d.item room))
  | _, some ⟨_, .text s⟩ => .text s
  | _, _ => .comment

mutual
/-- `node.textContent` -/
def Item.textContent : Item → Units
  | .text s => s
  | .comment => []
  | .element _ _ children => textContentOf children
def textContentOf : List Item → Units
  | [] => []
  | i :: is => i.textContent ++ textContentOf is
end

/-! ## The next node -/

/-- `nextHydratableInstance`, line 2961, with the nodes behind it: those that no fiber has taken yet, and the number of the first one. -/
structure Rest where
  first : Nat
  items : List Item

/-- `canHydrateTextInstance`, line 16722: the next text, with its number, and what is behind it. Comments are passed over (`getNextHydratable`, line 16774), and at the top of the page elements, too.
-/
def nextText (isTop : Bool) (n : Nat) : List Item → Option (Nat × Units × Rest)
  | [] => none
  | .text s :: is => some (n, s, ⟨n + 1, is⟩)
  | .comment :: is => nextText isTop (n + 1) is
  | i@(.element ..) :: is => if isTop then nextText isTop (n + i.size) is else none

/-- `canHydrateInstance`, line 16657: the next element, with what is in it. At the top of the page elements with another tag are passed over, and texts are not. -/
def nextElement (isTop : Bool) (tag : Units) (n : Nat) : List Item → Option (Nat × List Item × Rest)
  | [] | .text _ :: _ => none
  | .comment :: is => nextElement isTop tag (n + 1) is
  | i@(.element t _ children) :: is => if t == tag then some (n, children, ⟨n + i.size, is⟩) else if isTop then nextElement isTop tag (n + i.size) is else none

/-! ## The first render of a page that is there -/

/-- What `onRecoverableError` is told, line 2966: whether a text was another one, or something else. And `update` when React believes that another tree was rendered before it began, line 7924. -/
inductive Difference where
  | text
  | html
  | update

/-- `normalizeMarkupForTextOrAttribute`, line 14397: what the parser makes of line breaks and of U+0000 is no difference. -/
def normalized : Units → Units
  | [] => []
  | 0x0D :: 0x0A :: us => 0x0A :: normalized us
  | 0x0D :: us => 0x0A :: normalized us
  | u :: us => if u == 0 || u == 0xFFFD then normalized us else u :: normalized us

/-- `checkForUnmatchedText`, line 14402 -/
def isSameText (server client : Units) : Bool := normalized server == normalized client

/-- `suppressHydrationWarning={true}`: the texts right in this element aren't compared. -/
def Props.isQuiet (props : Props) : Bool := props.attributes.lookup ("suppressHydrationWarning" : Units) matches some (.bool true)

def Item.isComment : Item → Bool
  | .comment => true
  | _ => false

/-- Whether React is content with what is in an element when its fibers have taken their nodes: with the whole text when it's all that the element has (`prepareToHydrateHostInstance`, line 3032), and
otherwise when no node is left over (`popHydrationState`, line 3079). -/
def leftOver (props : Props) (inside : List Item) (left : Rest) : Option Difference := match props.only with
  | some v => if props.isQuiet || isSameText (textContentOf inside) (v.text?.getD []) then none else some .text
  | none => if left.items.all (·.isComment) then none else some .html

mutual
/-- `beginWork`, line 8032 and 8073, and `completeWork`, line 8468 and 8592: a fiber takes the next node. `isQuiet` is so for what is in an element with `suppressHydrationWarning`. -/
def Fiber.hydrate (isTop isQuiet : Bool) (r : Rest) : Fiber → Except Difference (Fiber × Rest)
  | .text p _ data old => match nextText isTop r.first r.items with
    | none => .error .html
    | some (n, s, r) => if isQuiet || isSameText s data then .ok (.text p n data old, r) else .error .text
  | .element p _ tag props old gone children => match nextElement isTop (tag.map small) r.first r.items with
    | none => .error .html
    | some (n, inside, r) => match hydrateAll false props.isQuiet ⟨n + 1, inside⟩ children with
      | .error e => .error e
      | .ok (children, left) => match leftOver props inside left with
        | some e => .error e
        | none => .ok (.element p n tag props old gone children, r)
  | .fragment p isNew gone children => match hydrateAll isTop isQuiet r children with
    | .error e => .error e
    | .ok (children, r) => .ok (.fragment p isNew gone children, r)
def hydrateAll (isTop isQuiet : Bool) (r : Rest) : List Fiber → Except Difference (List Fiber × Rest)
  | [] => .ok ([], r)
  | f :: fs => match f.hydrate isTop isQuiet r with
    | .error e => .error e
    | .ok (f, r) => match hydrateAll isTop isQuiet r fs with
      | .error e => .error e
      | .ok (fs, r) => .ok (f :: fs, r)
end

/-- The fibers of a first render, line 7952, each with the node that was there. What is left over at the top of the page is no difference (line 3071). For React the tree is another one than before
when it isn't `===`, line 7918, and *NaN* never is. -/
def takeOver (items : List Item) (t : Tree) : Except Difference (List Fiber) :=
  if t matches .number .nan then .error .update else
  (hydrateAll true false ⟨1, items⟩ (children false [] t { ops := [], next := 1 }).1).map (·.1)

/-- `hydrateRoot(container, t)`, line 18612, when these nodes are in the container: what React has then, what it asks of the DOM, and the difference that it reports. After one it renders `t` into the
container as into a new one, line 12113 and 7915. -/
def hydrateRoot (items : List Item) (t : Tree) : Root × List Op × Option Difference :=
  let next := 1 + sizeOfAll items
  match takeOver items t with
  | .ok fibers => ({ fibers, next }, [], none)
  | .error e => let (root, ops) := ({ next } : Root).render t; (root, ops, some e)

end ReactDom.Page
