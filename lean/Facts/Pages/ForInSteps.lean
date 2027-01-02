import Ecma.Lower.Literal
import EcmaEngine.KernelProgram
import Facts.Pages.BuiltIns

/-!
# The algorithms of a `for-in` loop on a page

`for (k in o)` gets its keys from an iterator (§14.7.5.9). On a page that iterator also remembers how the objects looked at the start, and the run stops where engines differ (`Facts.Pages.BuiltIns`). Here its
algorithms are literal code, so that a proof can look at each instruction.
-/

namespace Facts.Walking

open Ecma Ecma.Machine Facts

/-- The algorithms of the iterator. -/
def walking : List AlgId := [n%"EnumerateObjectProperties", n%"CreateForInIterator", n%"%ForInIteratorPrototype.next%", n%"BuiltIns.ChainForIn", n%"BuiltIns.EntryForIn", n%"BuiltIns.EnumerableKeys", n%"BuiltIns.KeysForIn",
  n%"BuiltIns.PropertyForIn", n%"BuiltIns.PrototypeForIn", n%"ordinary object.[[OwnPropertyKeys]]", n%"OrdinaryOwnPropertyKeys"]

/-- ES2026 as far as all engines do what it says, with the algorithms of the iterator. -/
def standard : Notation.Program :=
  let P := BuiltIns.asFarAsKnown Ecma.Gen.Es2026.program
  { P with algs := .ofEntries (P.algs.toList ++ BuiltIns.algs.map fun a => (a.id, a)) }

literal_program Steps := lower standard EcmaEngine.KernelTest.parser for walking

end Facts.Walking
