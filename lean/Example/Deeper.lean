import EcmaEngine.KernelProgram
import Facts.Deeper

/-!
Which algorithms of ES2026 look at an execution context below the running one (spec 031 DEC-4). In all others a call goes on in the same way however many contexts are below it.
-/

namespace Example.Deeper

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest Facts

/-- The algorithms with an instruction that is so. -/
def having (p : Instr → Bool) : List String :=
  ((es2026.defs.toList.flatMap (·.2)).filterMap fun (a, d) => match d with
    | .proc q => if q.code.toList.any fun l => p l.instr then some (Name.toString (ownerOf 8 a)) else none
    | .host => none).mergeSort

-- The first two are for a whole realm: `#collectGarbage` is the machine's own, and runs only when a host says so.
#guard having (instrReads false) == ["#collectGarbage", "AsyncGeneratorYield", "CreateIntrinsics", "GetActiveScriptOrModule"]
-- An engine with tail calls writes down how many contexts there are.
#guard having (instrReads true) == ["#collectGarbage", "AsyncGeneratorYield", "CreateIntrinsics", "GetActiveScriptOrModule", "PrepareForTailCall"]
-- Who makes a function asks for the topmost context that has a script.
#guard having asksScript == ["GetActiveScriptOrModule"]

/-- JavaScript in one engine. -/
abbrev Js : Model := EcmaEngine.model .v8

/-- A script, a context that has it, one that has none, as that of a built-in function, and one of which nobody knows. -/
def contexts : (Ref × Ref × Ref × Ref) × Js.Store :=
  let (script, σ) := Js.alloc Js.empty n%"Script Record" []
  let (own, σ) := Js.alloc σ n%"execution context" [(n%"ScriptOrModule", .record script)]
  let (none_, σ) := Js.alloc σ n%"execution context" [(n%"ScriptOrModule", .null)]
  let (open_, σ) := Js.alloc σ n%"execution context" [(n%"ScriptOrModule", mark 7)]
  ((script, own, none_, open_), σ)

def own : Ref := contexts.1.2.1
def none_ : Ref := contexts.1.2.2.1
def open_ : Ref := contexts.1.2.2.2
def found (cs : List Ref) : Value Js := Prim.scriptContext contexts.2 cs

-- When one of the piece's own contexts has a script, it's found, and what is below makes no difference.
#guard ownScript (M := Js) contexts.2 [own] && ownScript (M := Js) contexts.2 [none_, own]
#guard found [none_, own] == .record own && found [none_, own, open_] == .record own
-- Without one the answer depends on what is below, and nothing is said.
#guard !ownScript (M := Js) contexts.2 [none_] && found [none_] != found [none_, own]
-- So it is when it isn't known whether the context has one.
#guard !ownScript (M := Js) contexts.2 [open_, own]

end Example.Deeper
