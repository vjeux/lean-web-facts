import Facts.Walking
import ReactFiles.Jsx

/-!
# React's own `jsxs`

A compiler calls `jsxs` for an element with more than one child, and `jsx` for all others. In React's file both are the function `jsxProd`. The kernel finds that loading the file for the one or the
other ends in the same state, with the same function. So what `Jsx.lean` says of `jsx` holds for `jsxs`, too.
-/

namespace ReactFiles.Jsx

open ReactDom
open Ecma Ecma.Machine EcmaEngine Facts Facts.Exact Facts.Pieces Facts.Pieces.Loaded Facts.Json

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- After loading, `jsxs` and `jsx` are one function in one store. -/
theorem one_function : load standard script "jsxs" = load standard script "jsx" := by
  rw [load_walks, standard, Steps.eq_lower]
  kernel_computes

/-- What calls of `jsx` give, calls of `jsxs` give. -/
theorem CallsGive.jsxs {ds : List Data} {r : Data} (h : CallsGive "jsx" ds r) : CallsGive "jsxs" ds r := fun loaded_ => h (one_function.symm.trans loaded_)

/-- spec 031 FR8: what React's `jsxs` returns without a key, for every type and all values of the properties. -/
theorem jsxs_right {type : Data} {ps : List (Text × Data)} (h : ∃ names ∈ sets, Named names ps) : ∃ r, Elements.jsx loaded [type, .object ps] = some r ∧ CallsGive "jsxs" [type, .object ps] r :=
  (jsx_right h).imp fun _ h => ⟨h.1, CallsGive.jsxs h.2⟩

/-- The same with a String as the key. -/
theorem jsxs_key_right {type : Data} {ps : List (Text × Data)} {key : Text} (short : key.length ≤ longest) (h : ∃ names ∈ sets, Named names ps) :
    ∃ r, Elements.jsx loaded [type, .object ps, .val (.str key)] = some r ∧ CallsGive "jsxs" [type, .object ps, .val (.str key)] r :=
  (jsx_key_right short h).imp fun _ h => ⟨h.1, CallsGive.jsxs h.2⟩

end ReactFiles.Jsx
