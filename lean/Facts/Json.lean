import Facts.Said

/-!
# Answers that can be anything

What `JSON.parse` returns for a text that nobody knows gets a form only where a step asks: first the kind of value, then for an object whether it has a property of some
name. What is there is such an unknown again (spec 027 FR5). An `Answer` is such a form, and stands for all JSON values that have it. Each `Question` takes one of the
forms apart, and `covers` says that no JSON value gets lost on the way, whatever is asked and in whatever order. Who asks is not trusted.

Of an Array, too, only what is asked costs a case: it never has a property `user`, whatever its elements are, and its length is a whole number that nobody knows. Where a
step asks for an element, it has a form for each length up to `mostElements`. All longer ones are one form, `longer`, so that whoever says nothing of them has to say so.
-/

namespace Facts.Json

open Ecma Ecma.Machine EcmaEngine EcmaEngine.Pairs

/-- A JSON value. An object has each name once. -/
inductive Value where
  | null
  | bool (b : Bool)
  | number (x : sorts.Number)
  | string (s : Text)
  | array (vs : List Value)
  | object (ps : List (Text × Value))

/-- What is said of a JSON value. -/
inductive Answer where
  | any
  | null
  | bool (b : Bool)
  | number
  | string
  /-- an Array with any number of elements -/
  | list
  /-- an Array with these elements -/
  | array (es : List Answer)
  /-- an Array with more elements than are looked at -/
  | longer
  /-- Of these names it is said that the object doesn't have them, or what it has there. Of other names nothing is said. -/
  | object (fs : List (Text × Option Answer))
deriving Inhabited

def mostElements : Nat := 2

/-- A JSON value has a form. -/
inductive Has : Answer → Value → Prop where
  | any (v : Value) : Has .any v
  | null : Has .null .null
  | bool (b : Bool) : Has (.bool b) (.bool b)
  | number (x : sorts.Number) : Has .number (.number x)
  | string (s : Text) : Has .string (.string s)
  | list (vs : List Value) : Has .list (.array vs)
  | array {es : List Answer} {vs : List Value} (size : vs.length = es.length) (each : ∀ (i : Nat) (e : Answer) (v : Value), es[i]? = some e → vs[i]? = some v → Has e v) :
      Has (.array es) (.array vs)
  | longer {vs : List Value} (h : mostElements < vs.length) : Has .longer (.array vs)
  | object {fs : List (Text × Option Answer)} {ps : List (Text × Value)} (without : ∀ s, (s, none) ∈ fs → lookup Hashed.same s ps = none)
      (there : ∀ s f, (s, some f) ∈ fs → (lookup Hashed.same s ps).isSome = true) (each : ∀ s f v, (s, some f) ∈ fs → lookup Hashed.same s ps = some v → Has f v) :
      Has (.object fs) (.object ps)

/-! ## Questions -/

/-- What a step can ask of a part of an answer. -/
inductive Question where
  /-- What kind of value is it? -/
  | kind
  /-- How many elements has the Array? -/
  | size
  /-- Has the object a property of this name? -/
  | name (s : Text)
deriving DecidableEq

/-- Where a part is: the number of an element or of a name, again and again. -/
abbrev Path := List Nat

/-- All kinds of values. -/
def kinds : List Answer := [.null, .bool true, .bool false, .number, .string, .list, .object []]

/-- An Array of each length. -/
def sizes : List Answer := (List.range (mostElements + 1)).map (fun n => .array (.replicate n .any)) ++ [.longer]

/-- The forms that a form is taken apart to. Where a question doesn't fit, the form stays. -/
def Question.split : Question → Answer → List Answer
  | .kind, .any => kinds
  | .size, .list => sizes
  | .name s, .object fs => [.object ((s, none) :: fs), .object ((s, some .any) :: fs)]
  | _, f => [f]

/-- The same for a part of it. -/
def Answer.ask (q : Question) : Path → Answer → List Answer
  | [], f => q.split f
  | i :: path, .array es => match es[i]? with
    | some e => (e.ask q path).map fun e => .array (es.set i e)
    | none => [.array es]
  | i :: path, .object fs => match fs[i]? with
    | some (s, some e) => (e.ask q path).map fun e => .object (fs.set i (s, some e))
    | _ => [.object fs]
  | _ :: _, f => [f]

theorem split_covers {q : Question} {f : Answer} {v : Value} (h : Has f v) : ∃ g ∈ q.split f, Has g v := by
  cases q with
  | kind =>
    cases f <;> try exact ⟨_, List.mem_singleton_self _, h⟩
    cases v with
    | null => exact ⟨.null, by simp [Question.split, kinds], .null⟩
    | bool b => exact ⟨.bool b, by cases b <;> simp [Question.split, kinds], .bool b⟩
    | number x => exact ⟨.number, by simp [Question.split, kinds], .number x⟩
    | string s => exact ⟨.string, by simp [Question.split, kinds], .string s⟩
    | object ps => exact ⟨.object [], by simp [Question.split, kinds], .object nofun nofun nofun⟩
    | array vs => exact ⟨.list, by simp [Question.split, kinds], .list vs⟩
  | size =>
    cases f <;> try exact ⟨_, List.mem_singleton_self _, h⟩
    cases h with
    | list vs =>
      by_cases hl : mostElements < vs.length
      · exact ⟨.longer, by simp [Question.split, sizes], .longer hl⟩
      · refine ⟨.array (.replicate vs.length .any), ?_, .array (by simp) fun i e w he hw => ?_⟩
        · simp only [Question.split, sizes, List.mem_append, List.mem_map, List.mem_range]
          exact .inl ⟨vs.length, by omega, rfl⟩
        · obtain rfl := (List.mem_replicate.1 (List.mem_of_getElem? he)).2
          exact .any _
  | name s =>
    cases f <;> try exact ⟨_, List.mem_singleton_self _, h⟩
    next fs =>
    cases h with
    | @object _ ps without there each =>
      cases hl : lookup Hashed.same s ps with
      | none =>
        refine ⟨_, List.mem_cons_self, .object (fun t ht => ?_) (fun t f ht => ?_) fun t f w ht => ?_⟩
        · rcases List.mem_cons.1 ht with e | ht
          · cases e; exact hl
          · exact without t ht
        · rcases List.mem_cons.1 ht with e | ht
          · cases e
          · exact there t f ht
        · rcases List.mem_cons.1 ht with e | ht
          · cases e
          · exact each t f w ht
      | some v =>
        refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .object (fun t ht => ?_) (fun t f ht => ?_) fun t f w ht => ?_⟩
        · rcases List.mem_cons.1 ht with e | ht
          · cases e
          · exact without t ht
        · rcases List.mem_cons.1 ht with e | ht
          · cases e; rw [hl]; rfl
          · exact there t f ht
        · rcases List.mem_cons.1 ht with e | ht
          · cases e; exact fun _ => .any w
          · exact each t f w ht

/-- No value gets lost by a question. -/
theorem ask_covers {q : Question} : ∀ {path : Path} {f : Answer} {v : Value}, Has f v → ∃ g ∈ f.ask q path, Has g v
  | [], _, _, h => split_covers h
  | i :: path, f, v, h => by
    cases h with
    | @array es vs size each =>
      simp only [Answer.ask]
      split
      · next e he =>
        obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.1 he
        obtain ⟨w, hw⟩ : ∃ w, vs[i]? = some w := ⟨_, List.getElem?_eq_getElem (size ▸ hi)⟩
        obtain ⟨g, hg, hgw⟩ := ask_covers (q := q) (path := path) (each i e w he hw)
        refine ⟨_, List.mem_map_of_mem hg, .array (by rw [List.length_set]; exact size) fun j e' v hj hv => ?_⟩
        rw [List.getElem?_set] at hj
        split at hj
        · next same => subst same; cases hj; rw [hw] at hv; cases hv; exact hgw
        · exact each j e' v hj hv
      · exact ⟨_, List.mem_singleton_self _, .array size each⟩
    | @object fs ps without there each =>
      simp only [Answer.ask]
      split
      · next s e he =>
        have hm := List.mem_of_getElem? he
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (there s e hm)
        obtain ⟨g, hg, hgw⟩ := ask_covers (q := q) (path := path) (each s e w hm hw)
        refine ⟨_, List.mem_map_of_mem hg, .object (fun t ht => ?_) (fun t f ht => ?_) fun t f v ht hv => ?_⟩
        · rcases List.mem_or_eq_of_mem_set ht with ht | e
          · exact without t ht
          · cases e
        · rcases List.mem_or_eq_of_mem_set ht with ht | e
          · exact there t f ht
          · cases e; exact there s _ hm
        · rcases List.mem_or_eq_of_mem_set ht with ht | e
          · exact each t f v ht hv
          · cases e; rw [hw] at hv; cases hv; exact hgw
      · exact ⟨_, List.mem_singleton_self _, .object without there each⟩
    | any => exact ⟨_, List.mem_singleton_self _, .any _⟩
    | null => exact ⟨_, List.mem_singleton_self _, .null⟩
    | bool => exact ⟨_, List.mem_singleton_self _, .bool _⟩
    | number => exact ⟨_, List.mem_singleton_self _, .number _⟩
    | string => exact ⟨_, List.mem_singleton_self _, .string _⟩
    | list => exact ⟨_, List.mem_singleton_self _, .list _⟩
    | longer hl => exact ⟨_, List.mem_singleton_self _, .longer hl⟩

/-! ## One question after the other -/

/-- A question about a part of one of the forms, the one with this number. -/
structure Asked where
  form : Nat
  path : Path
  question : Question

/-- The forms after a question: the others, and what this one was taken apart to. -/
def after (fs : List Answer) (a : Asked) : List Answer :=
  match fs[a.form]? with
  | some f => fs.eraseIdx a.form ++ f.ask a.question a.path
  | none => fs

/-- The forms that are left at the end, when one is known already. -/
def formsFrom (f : Answer) (as : List Asked) : List Answer := as.foldl after [f]

/-- The same, where it begins with an answer that can be anything. -/
def forms (as : List Asked) : List Answer := formsFrom .any as

theorem after_covers {fs : List Answer} {a : Asked} {v : Value} (h : ∃ f ∈ fs, Has f v) : ∃ f ∈ after fs a, Has f v := by
  obtain ⟨f, hf, hv⟩ := h
  unfold after
  split
  case h_2 => exact ⟨f, hf, hv⟩
  next g hg =>
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
  by_cases e : i = a.form
  · subst e
    rw [hg] at hi; cases hi
    obtain ⟨g', hg', hv'⟩ := ask_covers (q := a.question) (path := a.path) hv
    exact ⟨g', List.mem_append_right _ hg', hv'⟩
  · exact ⟨f, List.mem_append_left _ (List.mem_eraseIdx_iff_getElem?.2 ⟨i, e, hi⟩), hv⟩

/-- A value that has the first form has one of those that are left. -/
theorem covers_from {f : Answer} (as : List Asked) {v : Value} (h : Has f v) : ∃ g ∈ formsFrom f as, Has g v := by
  have step : ∀ (as : List Asked) (fs : List Answer), (∃ f ∈ fs, Has f v) → ∃ f ∈ as.foldl after fs, Has f v := by
    intro as
    induction as with
    | nil => exact fun _ h => h
    | cons a as ih => exact fun fs h => ih _ (after_covers h)
  exact step as _ ⟨f, List.mem_singleton_self _, h⟩

/-- spec 027 FR5: every JSON value has one of the forms that are left, whatever was asked. So what is right for each of these is right for every answer that is JSON. -/
theorem covers (as : List Asked) (v : Value) : ∃ f ∈ forms as, Has f v := covers_from as (.any v)

end Facts.Json
