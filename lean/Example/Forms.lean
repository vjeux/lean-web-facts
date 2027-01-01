import Facts.Json

/-!
A page reads `JSON.parse(answer()).user.name`. What the answer is gets asked step by step, and only what the page looks at: what kind of value it is, whether the object
has a `user`, and what kind of value that is. Each question takes one form apart, and every JSON value has one of the forms that are left (`Facts.Json.covers`, spec 027
FR5).
-/

namespace Example.Forms

open EcmaEngine Facts.Json

def user : Text := .ofUnits ("user".toList.map Char.toNat)

def isEmptyObject : Option Answer → Bool
  | some (.object []) => true
  | _ => false

/-- Whether it is said that the object has no `user`, and nothing else. -/
def hasNoUser : Option Answer → Bool
  | some (.object [(s, none)]) => decide (s = user)
  | _ => false

/-- Whether it is said that there is one, and nothing of what it is. -/
def hasSomeUser : Option Answer → Bool
  | some (.object [(s, some .any)]) => decide (s = user)
  | _ => false

def kind : List Asked := [⟨0, [], .kind⟩]
def whetherUser : List Asked := kind ++ [⟨6, [], .name user⟩]
def kindOfUser : List Asked := whetherUser ++ [⟨7, [0], .kind⟩]

-- null, true, false, a Number, a String, an Array and an object
#guard (forms kind).length == 7
#guard isEmptyObject (forms kind)[6]?
-- only the object is taken apart
#guard (forms whetherUser).length == 8
#guard hasNoUser (forms whetherUser)[6]?
#guard hasSomeUser (forms whetherUser)[7]?
#guard (forms kindOfUser).length == 14
-- an Array with no, one and two elements, and all longer ones, but only where somebody asks for the length
#guard (forms (kind ++ [⟨5, [], .size⟩])).length == 10

/-- Every answer that is JSON has one of these fourteen forms. -/
example (v : Value) : ∃ f ∈ forms kindOfUser, Has f v := covers _ v

end Example.Forms
