import ReactDom.Client.Hooks

/-!
# Hydration (#47)

`ReactDom/Hydrate.lean` says what React does with the page of a server for a tree without components. Nothing is said yet of components, nor of the names that `useId` gives in a browser.
-/

namespace ReactDom.Client

section
variable {W : Type}

/-- `useId`, line 5917 and 5621 -/
def useId : React W Val := stops

/-- `hydrateRoot`, line 18612: the container has the nodes that a server has sent, with the numbers from 1 on. -/
def hydrateRoot (_element : Val) (_nodes : List Page.Node) : React W Unit := stops

end

end ReactDom.Client
