import Facts.Templates

/-!
# What a loop over a list writes

A list of texts as HTML, and two ways to write it that have to be the same (spec 028 DEC-5).
-/

namespace Example.Template

open Facts

/-- The code units of a text. -/
def units (s : String) : List Nat := s.toList.map Char.toNat

/-- `"<ul>" + products.map(p => "<li>" + p + "</li>").join("") + "</ul>"` -/
def mapped : Facts.Template := { before := units "<ul>", round := [.always (units "<li>"), .element, .always (units "</li>")], behind := units "</ul>" }

/-- The same with its pieces cut in another way, as a loop can have them. -/
def looped : Facts.Template := { before := units "<ul>", round := [.always (units "<"), .always [], .always (units "li>"), .element, .always (units "</li"), .always (units ">")], behind := units "</ul>" }

example : mapped.text [units "tea", units "milk"] = units "<ul><li>tea</li><li>milk</li></ul>" := by decide +kernel

/-- They write the same for every list. -/
example (products : List (List Nat)) : mapped.text products = looped.text products := Template.same rfl rfl rfl (by decide +kernel) products

/-- One that forgets to close its element doesn't. -/
example : ∃ products, mapped.text products ≠ ({ mapped with round := [.always (units "<li>"), .element] } : Facts.Template).text products := ⟨[units "tea"], by decide +kernel⟩

/-- A separator is only between two elements. -/
example : ({ round := [.element], separator := units ", " } : Facts.Template).text [units "tea", units "milk"] = units "tea, milk" := by decide +kernel

end Example.Template
