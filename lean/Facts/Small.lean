import Facts.PiecesRight

/-!
# A piece as a small program

The plan of a piece says what one run with unknowns does, step by step, and its unknowns have numbers. `Prog` says the same for people, and for proofs: each value is said by its place, or as what
an operation gives for others. So two pieces of code that do the same are one program, whatever their variables are called and whatever else they compute on the way (spec 031 DEC-3).

A place is a part of what the piece gets, as its form takes it apart, and then what each call gave, one after the other. `small` reads the program off the plans, and `run_small` says that they
give the same. Whoever proves something about a function for every piece of data does it about this program, and there is no machine in it.
-/

namespace Facts.Pieces

open Ecma Ecma.Machine EcmaEngine Facts.Exact Facts.Json

/-! ## Programs -/

/-- What a piece leaves, or hands to another one. -/
inductive Arg where
  /-- what is at a place, or what an operation gives for such things -/
  | atom (a : Atom)
  /-- always the same value, such as *undefined*, or a function of the loaded program -/
  | const (v : Val sorts)
  /-- a new object with these names, in this order -/
  | object (ps : List (Text × Arg))
  /-- a new Array with these elements -/
  | list (es : List Arg)

mutual
/-- What a piece does, from some place on. -/
inductive Prog where
  /-- It leaves these things: first the value that it returns, and then what is in the cells that it may change. -/
  | give (outs : List Arg)
  /-- It depends on the answer to a question how it goes on. -/
  | ask (op : Op) (args : Atoms) (yes no : Prog)
  /-- A piece is called with these things. So many contexts are below it then. How it goes on depends on the form of what it leaves. -/
  | call (i : Nat) (args : List Arg) (depth : Nat) (rest : Cases)
  /-- Nothing is said of what happens here. -/
  | nothing
/-- What happens for each form that some things can have. The first one that fits counts. What is at the unknown places of the forms is at the next places then. -/
inductive Cases where
  | none
  | case (fs : List Form) (prog : Prog) (more : Cases)
end

instance : Inhabited Prog := ⟨.nothing⟩
instance : Inhabited Cases := ⟨.none⟩

/-- A piece: how many contexts it has at most, and what it does for each form of what it gets. -/
structure Part where
  height : Nat
  cases : Cases

section
variable (p : Profile) (answers : Answers)

mutual
/-- What an atom is, when these data are at the places. Operations are for data without parts. -/
noncomputable def atomIn (env : List Data) : Atom → Option (Val sorts)
  | .at i => match env[i]? with
    | some (.val v) => if isFree v then some v else none
    | _ => none
  | .text us => some (.str (.ofUnits us))
  | .int n => some (.math (.int n))
  | .num n => some (.num ((withAnswers p answers).numOf (.int n)))
  | .bool b => some (.bool b)
  | .app op args => match atomsIn env args with
    | some vs => match op.value (M := withAnswers p answers) vs with
      | some w => if isFree w then some w else none
      | none => none
    | none => none
noncomputable def atomsIn (env : List Data) : Atoms → Option (List (Val sorts))
  | .nil => some []
  | .cons a as => match atomIn env a, atomsIn env as with
    | some v, some vs => some (v :: vs)
    | _, _ => none
end

mutual
/-- What a piece leaves or hands on, when these data are at the places. -/
noncomputable def Arg.data (env : List Data) : Arg → Option Data
  | .atom (.at i) => env[i]?
  | .atom a => (atomIn p answers env a).map .val
  | .const v => some (.val v)
  | .object ps => match argParts env ps with
    | some ds => some (.object ds)
    | none => none
  | .list es => match argsData env es with
    | some ds => if ds.length ≤ mostLength then some (.list ds) else none
    | none => none
noncomputable def argParts (env : List Data) : List (Text × Arg) → Option (List (Text × Data))
  | [] => some []
  | (s, a) :: ps => match a.data env, argParts env ps with
    | some d, some ds => some ((s, d) :: ds)
    | _, _ => none
noncomputable def argsData (env : List Data) : List Arg → Option (List Data)
  | [] => some []
  | a :: as => match a.data env, argsData env as with
    | some d, some ds => some (d :: ds)
    | _, _ => none
end

mutual
/-- What a program leaves, when these data are at the places. `call` says it of the pieces that it calls. -/
noncomputable def Prog.run (call : Nat → Nat → List Data → Option (List Data)) (room : Nat) : Prog → List Data → Option (List Data)
  | .give outs, env => argsData p answers env outs
  | .ask op args yes no, env => match atomIn p answers env (.app op args) with
    | some (.bool true) => yes.run call room env
    | some (.bool false) => no.run call room env
    | _ => none
  | .call i args depth rest, env => match argsData p answers env args with
    | some ds => match call i (room - depth) ds with
      | some rs => rest.run call room env rs
      | none => none
    | none => none
  | .nothing, _ => none
/-- The same for the first case whose forms fit to some things. -/
noncomputable def Cases.run (call : Nat → Nat → List Data → Option (List Data)) (room : Nat) : Cases → (env things : List Data) → Option (List Data)
  | .none, _, _ => none
  | .case fs prog more, env, ds => match allParts fs ds with
    | some parts => prog.run call room (env ++ parts)
    | none => more.run call room env ds
end

/-- What a piece of a small program leaves for some data, in `fuel` calls inside each other, and with room for so many contexts. -/
noncomputable def runs (known : (i : Nat) → (room : Nat) → List Data → Option (List Data)) (code : List Part) : (fuel : Nat) → (i : Nat) → (room : Nat) → List Data → Option (List Data)
  | 0, _, _, _ => none
  | fuel + 1, i, room, ds => match known i room ds with
    | some r => some r
    | none => match code[i]? with
      | some q => match Nat.ble q.height room with
        | true => q.cases.run p answers (runs known code fuel) room [] ds
        | false => none
      | none => none

end

/-! ## Read off the plans -/

/-- The atom of a value, when each unknown has one. -/
def atomAt (names : List Atom) : Val sorts → Option Atom
  | .sym r => if unknownsFrom ≤ r then names[r - unknownsFrom]? else none
  | .real x => match marked x with
    | some r => if unknownsFrom ≤ r then names[r - unknownsFrom]? else none
    | none => none
  | .str s => some (.text s.units)
  | .bool b => some (.bool b)
  | .math (.int n) => some (.int n)
  | .num x => match integerOf (M := EcmaEngine.model .v8) (.num x) with
    | some n => if (.num ((EcmaEngine.model .v8).numOf (.int n)) : Val sorts) = .num x then some (.num n) else none
    | none => none
  | _ => none

def atomsAt (names : List Atom) : List (Val sorts) → Option Atoms
  | [] => some .nil
  | v :: vs => match atomAt names v, atomsAt names vs with
    | some a, some as => some (.cons a as)
    | _, _ => none

def argAt (names : List Atom) (v : Val sorts) : Option Arg := match atomAt names v with
  | some a => some (.atom a)
  | none => match v with
    | .undefined | .null | .obj _ | .num _ | .big _ => some (.const v)
    | .sym r => if unknownsFrom ≤ r then none else some (.const v)
    | _ => none

mutual
def Made.small (names : List Atom) : Made → Option Arg
  | .val v => argAt names v.val
  | .object _ _ ps => (partsSmall names ps).map .object
  | .list _ _ es => (allSmall names es).map .list
def partsSmall (names : List Atom) : List (Text × Made) → Option (List (Text × Arg))
  | [] => some []
  | (s, x) :: ps => match x.small names, partsSmall names ps with
    | some a, some as => some ((s, a) :: as)
    | _, _ => none
def allSmall (names : List Atom) : List Made → Option (List Arg)
  | [] => some []
  | x :: xs => match x.small names, allSmall names xs with
    | some a, some as => some (a :: as)
    | _, _ => none
end

mutual
/-- How many unknown places a form has. -/
def Form.places : Form → Nat
  | .exactly _ => 0
  | .text _ | .number | .any => 1
  | .object fs => placesOf fs
  | .list fs => allPlaces fs
def placesOf : List (Text × Form) → Nat
  | [] => 0
  | (_, f) :: fs => f.places + placesOf fs
def allPlaces : List Form → Nat
  | [] => 0
  | f :: fs => f.places + allPlaces fs
end

/-- Some places, from the `n`th on. -/
def placesFrom (n k : Nat) : List Atom := (List.range k).map fun i => .at (n + i)

mutual
/-- A plan as a program. A term is only another name for what it computes, so it is where it is used, and nowhere else. `n` is how many places there are. -/
def Plan.small : Plan → (names : List Atom) → (n : Nat) → Option Prog
  | .give outs, names, _ => (allSmall names outs).map .give
  | .go _ rest, names, n => rest.small names n
  | .term t rest, names, n => match atomsAt names t.args with
    | some as => rest.small (names ++ [.app t.op as]) n
    | none => none
  | .ask op args yes no, names, n => match atomsAt names args, yes.small names n, no.small names n with
    | some as, some y, some n => some (.ask op as y n)
    | _, _, _ => none
  | .call c rest, names, n => match allSmall names c.args, rest.small names n with
    | some as, some r => some (.call c.piece as c.depth r)
    | _, _ => none
  | .nothing, _, _ => some .nothing
def Plans.small : Plans → (names : List Atom) → (n : Nat) → Option Cases
  | .none, _, _ => some .none
  | .case fs plan more, names, n =>
    let k := allPlaces fs
    match plan.small (names ++ placesFrom n k) (n + k), more.small names n with
    | some prog, some rest => some (.case fs prog rest)
    | _, _ => none
end

/-- Some pieces as a small program. -/
def small : List Piece → Option (List Part)
  | [] => some []
  | q :: qs => match q.cases.small [] 0, small qs with
    | some cases_, some rest => some ({ height := q.height, cases := cases_ } :: rest)
    | _, _ => none

/-! ## They give the same -/

mutual
/-- Whether an atom speaks of the first `n` places only. -/
def isBelow (n : Nat) : Atom → Bool
  | .at i => Nat.blt i n
  | .app _ args => areBelow n args
  | _ => true
def areBelow (n : Nat) : Atoms → Bool
  | .nil => true
  | .cons a as => isBelow n a && areBelow n as
end

section
variable {p : Profile} {answers : Answers}

mutual
/-- Then more places change nothing. -/
theorem atomIn_append {env : List Data} {ds : List Data} : ∀ {a : Atom}, isBelow env.length a = true → atomIn p answers (env ++ ds) a = atomIn p answers env a
  | .at i, h => by
    have lt : i < env.length := Nat.blt_eq.mp h
    simp only [atomIn, List.getElem?_append_left lt]
  | .app op args, h => by simp only [atomIn, atomsIn_append (ds := ds) (show areBelow env.length args = true from h)]
  | .text _, _ | .int _, _ | .num _, _ | .bool _, _ => rfl
theorem atomsIn_append {env : List Data} {ds : List Data} : ∀ {as : Atoms}, areBelow env.length as = true → atomsIn p answers (env ++ ds) as = atomsIn p answers env as
  | .nil, _ => rfl
  | .cons a as, h => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
    simp only [atomsIn, atomIn_append (ds := ds) h₁, atomsIn_append (ds := ds) h₂]
end

theorem data_append {env ds : List Data} {a : Atom} (h : isBelow env.length a = true) : (Arg.atom a).data p answers (env ++ ds) = (Arg.atom a).data p answers env := by
  cases a with
  | «at» i => exact List.getElem?_append_left (Nat.blt_eq.mp h)
  | _ => simp only [Arg.data, atomIn_append (ds := ds) h]

mutual
theorem isBelow_mono {n m : Nat} (le : n ≤ m) : ∀ {a : Atom}, isBelow n a = true → isBelow m a = true
  | .at _, h => Nat.blt_eq.mpr (Nat.lt_of_lt_of_le (Nat.blt_eq.mp h) le)
  | .app _ args, h => areBelow_mono le (as := args) h
  | .text _, _ | .int _, _ | .num _, _ | .bool _, _ => rfl
theorem areBelow_mono {n m : Nat} (le : n ≤ m) : ∀ {as : Atoms}, areBelow n as = true → areBelow m as = true
  | .nil, _ => rfl
  | .cons _ as, h => Bool.and_eq_true_iff.2 ⟨isBelow_mono le (Bool.and_eq_true_iff.1 h).1, areBelow_mono le (as := as) (Bool.and_eq_true_iff.1 h).2⟩
end

/-- What an atom gives has no address in it, and is what stands at its place. -/
theorem atomIn_data {env : List Data} {a : Atom} {w : Val sorts} (h : atomIn p answers env a = some w) : (Arg.atom a).data p answers env = some (.val w) ∧ isFree w = true := by
  cases a with
  | «at» i =>
    simp only [atomIn] at h
    split at h
    · next v hv =>
      split at h
      · next free => cases h; exact ⟨hv, free⟩
      · cases h
    · cases h
  | app op args =>
    refine ⟨by simp only [Arg.data, h]; rfl, ?_⟩
    simp only [atomIn] at h
    split at h
    · split at h
      · split at h
        · next free => cases h; exact free
        · cases h
      · cases h
    · cases h
  | _ => cases h; exact ⟨rfl, rfl⟩

/-- Each unknown of a plan has an atom that says what it is: in the plan these data are at the unknowns, and in the program those are at the places. -/
structure Tells (p : Profile) (answers : Answers) (env env' : List Data) (names : List Atom) : Prop where
  size : names.length = env.length
  says : ∀ (i : Nat) (a : Atom) (d : Data), names[i]? = some a → (Arg.atom a).data p answers env' = some d → env[i]? = some d
  below : ∀ a ∈ names, isBelow env'.length a = true

variable {env env' : List Data} {names : List Atom}

theorem atomAt_sound (h : Tells p answers env env' names) {v : Val sorts} {a : Atom} {d : Data} (ha : atomAt names v = some a) (hd : (Arg.atom a).data p answers env' = some d) : dataOf env v = some d := by
  unfold atomAt at ha
  split at ha
  · next r =>
    split at ha
    · next le => unfold dataOf; rw [ite_eq_left le]; exact h.says _ a d ha hd
    · cases ha
  · next x =>
    split at ha
    · next r hm =>
      split at ha
      · next le => simp only [dataOf, hm]; rw [ite_eq_left le]; exact h.says _ a d ha hd
      · cases ha
    · cases ha
  · next s =>
    cases ha
    cases hd
    exact congrArg (fun s => some (Data.val (.str s))) ((EcmaEngine.model .v8).laws.strUnits_inj _ _ ((EcmaEngine.model .v8).laws.strUnits_of _ ((EcmaEngine.model .v8).laws.strUnits_lt s))).symm
  · cases ha; cases hd; rfl
  · cases ha; cases hd; rfl
  · next x =>
    split at ha
    · next n hn =>
      split at ha
      · next e => cases ha; cases hd; exact congrArg (fun v => some (Data.val v)) e.symm
      · cases ha
    · cases ha
  · cases ha

theorem atomAt_below {n : Nat} (h : ∀ a ∈ names, isBelow n a = true) {v : Val sorts} {a : Atom} (ha : atomAt names v = some a) : isBelow n a = true := by
  unfold atomAt at ha
  split at ha
  · split at ha
    · exact h a (List.mem_of_getElem? ha)
    · cases ha
  · split at ha
    · split at ha
      · exact h a (List.mem_of_getElem? ha)
      · cases ha
    · cases ha
  · cases ha; rfl
  · cases ha; rfl
  · cases ha; rfl
  · split at ha
    · split at ha
      · cases ha; rfl
      · cases ha
    · cases ha
  · cases ha

theorem atomsAt_below {n : Nat} (h : ∀ a ∈ names, isBelow n a = true) : ∀ {vs : List (Val sorts)} {as : Atoms}, atomsAt names vs = some as → areBelow n as = true
  | [], _, e => by cases e; rfl
  | v :: vs, _, e => by
    unfold atomsAt at e
    split at e
    · next a as ha has => cases e; exact Bool.and_eq_true_iff.2 ⟨atomAt_below h ha, atomsAt_below h has⟩
    · cases e

theorem atomsAt_sound (h : Tells p answers env env' names) : ∀ {vs : List (Val sorts)} {as : Atoms} {ws : List (Val sorts)}, atomsAt names vs = some as → atomsIn p answers env' as = some ws →
    ∃ es, allData env vs = some es ∧ asFree es = some ws
  | [], _, _, e, hw => by cases e; cases hw; exact ⟨[], rfl, rfl⟩
  | v :: vs, _, _, e, hw => by
    unfold atomsAt at e
    split at e
    · next a as ha has =>
      cases e
      simp only [atomsIn] at hw
      split at hw
      · next w ws hw₁ hws =>
        cases hw
        obtain ⟨es, he, hf⟩ := atomsAt_sound h has hws
        obtain ⟨data, free⟩ := atomIn_data hw₁
        exact ⟨.val w :: es, by simp only [allData, atomAt_sound h ha data, he], by simp only [asFree, free, hf]⟩
      · cases hw
    · cases e

theorem app_sound (h : Tells p answers env env' names) {op : Op} {vs : List (Val sorts)} {as : Atoms} {w : Val sorts} (ha : atomsAt names vs = some as)
    (hw : atomIn p answers env' (.app op as) = some w) : valueOf p answers env op vs = some w := by
  simp only [atomIn] at hw
  split at hw
  · next ws hws =>
    split at hw
    · next u hu =>
      split at hw
      · next free =>
        cases hw
        obtain ⟨es, he, hf⟩ := atomsAt_sound h ha hws
        exact valueOf_of he hf hu free
      · cases hw
    · cases hw
  · cases hw

theorem argAt_sound (h : Tells p answers env env' names) {v : Val sorts} {a : Arg} {d : Data} (ha : argAt names v = some a) (hd : a.data p answers env' = some d) : dataOf env v = some d := by
  unfold argAt at ha
  split at ha
  · next a hn => cases ha; exact atomAt_sound h hn hd
  · split at ha <;> first
      | (cases ha; cases hd; rfl)
      | (cases ha; done)
      | skip
    split at ha
    · cases ha
    · next nl => cases ha; cases hd; unfold dataOf; rw [ite_eq_right nl]

mutual
theorem made_sound (h : Tells p answers env env' names) : ∀ {x : Made} {a : Arg} {d : Data}, x.small names = some a → a.data p answers env' = some d → x.data env = some d
  | .val v, a, d, ha, hd => argAt_sound h ha hd
  | .object r l ps, a, d, ha, hd => by
    obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.1 ha
    unfold Arg.data at hd
    split at hd
    · next ds hds => cases hd; unfold Made.data; rw [parts_sound h has hds]
    · cases hd
  | .list r l es, a, d, ha, hd => by
    obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.1 ha
    unfold Arg.data at hd
    split at hd
    · next ds hds =>
      split at hd
      · next few => cases hd; unfold Made.data; rw [all_sound h has hds]; exact ite_eq_left few
      · cases hd
    · cases hd
theorem parts_sound (h : Tells p answers env env' names) : ∀ {ps : List (Text × Made)} {as : List (Text × Arg)} {ds : List (Text × Data)}, partsSmall names ps = some as → argParts p answers env' as = some ds →
    partsData env ps = some ds
  | [], _, _, e, hd => by cases e; cases hd; rfl
  | (s, x) :: ps, _, _, e, hd => by
    unfold partsSmall at e
    split at e
    · next a as ha has =>
      cases e
      simp only [argParts] at hd
      split at hd
      · next d ds hd₁ hds => cases hd; simp only [partsData, made_sound h ha hd₁, parts_sound h has hds]
      · cases hd
    · cases e
theorem all_sound (h : Tells p answers env env' names) : ∀ {xs : List Made} {as : List Arg} {ds : List Data}, allSmall names xs = some as → argsData p answers env' as = some ds → madeData env xs = some ds
  | [], _, _, e, hd => by cases e; cases hd; rfl
  | x :: xs, _, _, e, hd => by
    unfold allSmall at e
    split at e
    · next a as ha has =>
      cases e
      simp only [argsData] at hd
      split at hd
      · next d ds hd₁ hds => cases hd; simp only [madeData, made_sound h ha hd₁, all_sound h has hds]
      · cases hd
    · cases e
end

/-- One unknown more, with an atom that speaks of no new place. -/
theorem Tells.term (h : Tells p answers env env' names) {a : Atom} {d : Data} (below : isBelow env'.length a = true) (is : ∀ e, (Arg.atom a).data p answers env' = some e → d = e) :
    Tells p answers (env ++ [d]) env' (names ++ [a]) where
  size := by rw [List.length_append, List.length_append, h.size]; rfl
  says i b e hb he := by
    rcases Json.getElem?_either hb with old | ⟨j, rfl, new⟩
    · exact Json.getElem?_left (h.says i b e old he)
    · cases j with
      | succ j => cases new
      | zero => cases new; rw [Nat.add_zero, h.size, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; exact congrArg some (is e he)
  below b hb := by
    rcases List.mem_append.1 hb with hb | hb
    · exact h.below b hb
    · rw [List.mem_singleton.1 hb]; exact below

/-- More unknowns, which are at the next places. -/
theorem Tells.place (h : Tells p answers env env' names) (ds : List Data) : Tells p answers (env ++ ds) (env' ++ ds) (names ++ placesFrom env'.length ds.length) where
  size := by rw [List.length_append, List.length_append, h.size]; simp only [placesFrom, List.length_map, List.length_range]
  says i b e hb he := by
    rcases Json.getElem?_either hb with old | ⟨j, rfl, new⟩
    · rw [data_append (h.below b (List.mem_of_getElem? old))] at he
      exact Json.getElem?_left (h.says i b e old he)
    · unfold placesFrom at new
      rw [List.getElem?_map] at new
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 new
      have lt := (List.getElem?_eq_some_iff.1 hk).1
      rw [List.length_range] at lt
      rw [List.getElem?_range lt] at hk
      cases hk
      have he : (env' ++ ds)[env'.length + j]? = some e := he
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at he
      rw [h.size, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact he
  below b hb := by
    have le : env'.length ≤ (env' ++ ds).length := by rw [List.length_append]; exact Nat.le_add_right _ _
    rcases List.mem_append.1 hb with hb | hb
    · exact isBelow_mono le (h.below b hb)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
      exact Nat.blt_eq.mpr (by rw [List.length_append]; exact Nat.add_lt_add_left (List.mem_range.1 hk) _)

mutual
/-- As many things are at the unknown places of a form as there are such places. -/
theorem parts_length : ∀ {f : Form} {d : Data} {ds : List Data}, f.parts d = some ds → ds.length = f.places
  | .exactly v, d, ds, h => by
    cases d with
    | object | list | content => cases h
    | val u => simp only [Form.parts] at h; split at h <;> cases h; rfl
  | .text most, d, ds, h => by
    cases d with
    | object | list | content => cases h
    | val u => cases u with
      | str s => simp only [Form.parts] at h; split at h <;> cases h; rfl
      | _ => cases h
  | .number, d, ds, h => by
    cases d with
    | object | list | content => cases h
    | val u => cases u <;> cases h; rfl
  | .any, d, ds, h => by
    have h : some [d] = some ds := by cases d <;> exact h
    cases h; rfl
  | .object fs, d, ds, h => by
    cases d with
    | val | list | content => cases h
    | object ps => exact partsOf_length (fs := fs) h
  | .list fs, d, ds, h => by
    cases d with
    | val | object | content => cases h
    | list es =>
      simp only [Form.parts] at h
      split at h
      · exact allParts_length (fs := fs) h
      · cases h
theorem partsOf_length : ∀ {fs : List (Text × Form)} {ps : List (Text × Data)} {ds : List Data}, partsOf fs ps = some ds → ds.length = placesOf fs
  | [], ps, ds, h => by cases ps <;> cases h; rfl
  | (s, f) :: fs, ps, ds, h => by
    cases ps with
    | nil => cases h
    | cons q ps =>
      obtain ⟨t, d⟩ := q
      simp only [partsOf] at h
      split at h
      · split at h
        · next a b ha hb => cases h; rw [List.length_append, parts_length ha, partsOf_length hb]; rfl
        · cases h
      · cases h
theorem allParts_length : ∀ {fs : List Form} {ds parts : List Data}, allParts fs ds = some parts → parts.length = allPlaces fs
  | [], ds, parts, h => by cases ds <;> cases h; rfl
  | f :: fs, ds, parts, h => by
    cases ds with
    | nil => cases h
    | cons d ds =>
      simp only [allParts] at h
      split at h
      · next a b ha hb => cases h; rw [List.length_append, parts_length ha, allParts_length hb]; rfl
      · cases h
end

section
variable {call call' : Nat → Nat → List Data → Option (List Data)} (hcall : ∀ {i room : Nat} {ds rs : List Data}, call' i room ds = some rs → call i room ds = some rs) {room : Nat} {rs : List Data}
include hcall

set_option linter.unusedSectionVars false in
mutual
/-- spec 031 DEC-3: what the small program gives, the plan gives. -/
theorem plan_small : ∀ {plan : Plan} {names : List Atom} {n : Nat} {prog : Prog} {env env' : List Data}, plan.small names n = some prog → Tells p answers env env' names → env'.length = n →
      prog.run p answers call' room env' = some rs → plan.run p answers call room env = some rs
  | .give outs, names, n, prog, env, env', hp, h, _, hr => by
    obtain ⟨as, ha, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact all_sound h ha hr
  | .nothing, _, _, _, _, _, hp, _, _, hr => by cases hp; cases hr
  | .go _ rest, names, n, prog, env, env', hp, h, hn, hr => plan_small (plan := rest) hp h hn hr
  | .term t rest, names, n, prog, env, env', hp, h, hn, hr => by
    unfold Plan.small at hp
    split at hp
    · next as has =>
      refine plan_small (plan := rest) hp (h.term (atomsAt_below (by exact h.below) has) fun e he => ?_) hn hr
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 he
      rw [app_sound h has hw]
    · cases hp
  | .ask op args yes no, names, n, prog, env, env', hp, h, hn, hr => by
    unfold Plan.small at hp
    split at hp
    · next as y no' has hy hno =>
      cases hp
      simp only [Prog.run] at hr
      split at hr
      · next hv => simp only [Plan.run, app_sound h has hv]; exact plan_small hy h hn hr
      · next hv => simp only [Plan.run, app_sound h has hv]; exact plan_small hno h hn hr
      · cases hr
    · cases hp
  | .call c rest, names, n, prog, env, env', hp, h, hn, hr => by
    unfold Plan.small at hp
    split at hp
    · next as r' has hr' =>
      cases hp
      simp only [Prog.run] at hr
      split at hr
      · next ds hds =>
        split at hr
        · next rs₁ hd => simp only [Plan.run, all_sound h has hds, hcall hd]; exact plans_small hr' h hn hr
        · cases hr
      · cases hr
    · cases hp
theorem plans_small : ∀ {plans : Plans} {names : List Atom} {n : Nat} {cases_ : Cases} {env env' ds : List Data}, plans.small names n = some cases_ → Tells p answers env env' names → env'.length = n →
      cases_.run p answers call' room env' ds = some rs → plans.run p answers call room env ds = some rs
  | .none, _, _, _, _, _, _, hp, _, _, hr => by cases hp; cases hr
  | .case fs plan more, names, n, cases_, env, env', ds, hp, h, hn, hr => by
    unfold Plans.small at hp
    dsimp only at hp
    split at hp
    · next prog rest hp' hm =>
      cases hp
      simp only [Cases.run] at hr
      split at hr
      · next parts ha =>
        simp only [Plans.run, ha]
        subst hn
        rw [← allParts_length ha] at hp'
        exact plan_small hp' (h.place parts) (by rw [List.length_append]) hr
      · next ha => simp only [Plans.run, ha]; exact plans_small hm h hn hr
    · cases hp
end

end

theorem small_at : ∀ {ps : List Piece} {code : List Part} {i : Nat} {part : Part}, small ps = some code → code[i]? = some part → ∃ q, ps[i]? = some q ∧ q.height = part.height ∧ q.cases.small [] 0 = some part.cases
  | [], _, _, _, h, hi => by cases h; cases hi
  | q :: qs, _, i, part, h, hi => by
    unfold small at h
    split at h
    · next cases_ rest hc hr =>
      cases h
      cases i with
      | zero => cases hi; exact ⟨q, rfl, rfl, hc⟩
      | succ i => exact small_at (ps := qs) hr hi
    · cases h

/-- spec 031 DEC-3: what some pieces give as a small program, they give by their plans. So with `pieces_right` every real run gives it. -/
theorem run_small {known : Nat → Nat → List Data → Option (List Data)} {ps : List Piece} {code : List Part} (hc : small ps = some code) :
    ∀ {fuel i room : Nat} {ds rs : List Data}, runs p answers known code fuel i room ds = some rs → run p answers known ps fuel i room ds = some rs
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, i, room, ds, rs, h => by
    unfold runs at h
    unfold run
    split at h
    · next hk => rw [hk]; exact h
    · next hk =>
      rw [hk]
      split at h
      · next part hi =>
        obtain ⟨q, hq, height, cases_⟩ := small_at hc hi
        split at h
        · next high =>
          rw [hq]
          dsimp only
          rw [height, high]
          exact plans_small (fun h => run_small hc h) cases_ ⟨rfl, fun _ _ _ ha => (nomatch ha), fun _ ha => (nomatch ha)⟩ rfl h
        · cases h
      · cases h

end

end Facts.Pieces
