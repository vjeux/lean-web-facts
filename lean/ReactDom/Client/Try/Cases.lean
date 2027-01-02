import ReactDom.Client.Try.Play

/-!
# What no app can show yet

Some lines of React only matter together with something that isn't described yet. So these cases run one function of `ReactDom/Client` by itself.
-/

namespace ReactDom.Client.Try.Cases

/-! Line 3659: a fiber for `memo` has another tag after its first render, and it stays for an element of the same type. -/

def kept (n : Nat) : Val := .obj n (.memo (.obj 1 .function) .null)

#guard ({ tag := 15, elementType := kept 2 } : FiberNode).isFor { tag := 14, gets := .null, type := kept 2 }
#guard !({ tag := 15, elementType := kept 2 } : FiberNode).isFor { tag := 14, gets := .null, type := kept 3 }
-- what isn't an element has no type, and then the tag counts
#guard ({ tag := 7 } : FiberNode).isFor { tag := 7, gets := .null }
#guard !({ tag := 6 } : FiberNode).isFor { tag := 7, gets := .null }

/-! Line 4957: when no update is left in a queue, it doesn't know any transition either. -/

/-- A component with one state, in whose queue were updates of a transition, and what its queue knows after a render with these updates -/
def lanesAfter (pending : List Update) : Option Nat := do
  let all : React Unit Nat := do
    modify fun s => { s with queues := s.queues.push { pending, lanes := 256, lastRenderedReducer := some .basic } }
    let f ← createFiber 0 .null none
    write f ({ · with hooks := [{ queue := some 1 }] })
    modify ({ · with currentlyRenderingFiber := some f, renderLanes := 256 })
    let _ ← updateReducerImpl { call := fun _ _ => stops } 0 .basic
    return (← readQueue 1).lanes
  let (.ok lanes, _) ← all.run.run (createRoot ()) | none
  return lanes

#guard lanesAfter [] = some 0
#guard lanesAfter [{ lane := 256, action := .text [] }] = some 256

end ReactDom.Client.Try.Cases
