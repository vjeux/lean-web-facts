import EcmaEngine.ShortcutCorrect
import Facts.Reading

/-!
# An element whose number isn't known

`Get` with the text of an index returns the element with that number, in the steps of ES2026, for every number below the length (spec 028 DEC-5).
-/

namespace Example.Reading

open Ecma Ecma.Machine Facts Facts.Elements EcmaEngine EcmaEngine.KernelTest
open EcmaEngine.ShortcutCorrect

/-- ES2026 has the steps that are spoken of. -/
theorem has_reading : HasReading es2026.plain where
  steps a _ := by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]
  properties := the_standard_has_properties

/-- Whatever the model is, whatever the elements are and however many: `products[k]` is the element with the number *k*. -/
example {M : Model} {H : HostOps M} {cx : List Ref} {ag : Ref} {σ : M.Store} {products : Ref} {elements : List (LanguageValue M.toSorts)} (is : Has σ products elements)
    (plain : IsRead σ products) {k : Nat} (below : k < elements.length) (most : elements.length ≤ 4294967295) :
    EndsIn es2026.plain H cx ag σ n%"Get" [.obj products, .str (M.strOfUnits (numberUnits (M.numOf (.int k) : M.Number)))] fun x σ' => x = .normal elements[k].val ∧ Keeps σ σ' :=
  gets has_reading (k := .str _) plain (is.at below most)

end Example.Reading
