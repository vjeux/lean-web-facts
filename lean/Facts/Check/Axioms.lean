import Lean
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.Old
import Std

/-!
# What the theorems rest on

`facts-check axioms [library…]` loads every module of each library (`Base`, `Facts`, `Example` and `ReactDom` when none is named), and looks at every theorem and definition there. It fails when one
of them rests on an axiom other than `propext`, `Quot.sound` and `Classical.choice`, when a library declares an axiom, when a definition that a theorem's statement speaks of is
`implemented_by`, `extern` or `partial`, and when a module of a library is not built.

A statement also speaks of what its definitions are made of. There `implemented_by` and `extern` are refused, too: compiled code would do something else than the theorem says. But what
is `opaque` can stand there, and `partial` makes a definition so: no proof can say anything of what it gives, so the theorem holds whatever that is.
-/

open Lean

namespace Facts.Check.Axioms

/-- The axioms a theorem may rest on. -/
def allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]

/-- Every Lean file under `root`. -/
def leanFiles (root : System.FilePath) : IO (Array System.FilePath) := do
  let mut stack := #[root]
  let mut out := #[]
  while !stack.isEmpty do
    let dir := stack.back!
    stack := stack.pop
    if !(← dir.isDir) then continue
    for entry in (← dir.readDir) do
      if ← entry.path.isDir then
        stack := stack.push entry.path
      else if entry.path.extension == some "lean" then
        out := out.push entry.path
  return out

/-- `lean/Facts/Sign.lean` as `Facts.Sign`. -/
def moduleOf (src : System.FilePath) (path : System.FilePath) : Option Name :=
  let srcParts := src.components
  let pathParts := (path.withExtension "").components
  if pathParts.take srcParts.length == srcParts then
    some <| (pathParts.drop srcParts.length).foldl (init := (.anonymous : Name)) fun n part => .str n part
  else none

/-- Modules of `library` whose source is under `lean/library`. -/
def modulesOf (src : System.FilePath) (library : String) : IO (Array Name) := do
  let root := src / library
  let files ← leanFiles root
  let extra := src / (library ++ ".lean")
  let files := if ← extra.pathExists then files.push extra else files
  let mut mods := #[]
  for path in files do
    match moduleOf src path with
    | some m => mods := mods.push m
    | none => pure ()
  return mods

/-- Whether the compiled module is in `.lake/build/lib/lean`. This toolchain writes `.slean`. -/
def built (mod : Name) : IO Bool := do
  let base := System.FilePath.mk ".lake/build/lib/lean" / (mod.toString.replace "." "/")
  let slean ← (base.addExtension "slean").pathExists
  let olean ← (base.addExtension "olean").pathExists
  return slean || olean

/-- Whether `n` was declared in one of `mods`. -/
def ours (env : Environment) (mods : Array Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => mods.contains env.header.moduleNames[i.toNat]!
  | none => false

/-- The constants a declaration mentions. -/
def uses (info : ConstantInfo) : Array Name :=
  let type := info.type.getUsedConstants
  match info with
  | .defnInfo v | .thmInfo v | .opaqueInfo v => type ++ v.value.getUsedConstants
  | .inductInfo v => type ++ v.ctors.toArray
  | .ctorInfo v => type.push v.induct
  | .recInfo v => v.rules.foldl (init := type) fun all r => all ++ r.rhs.getUsedConstants
  | .axiomInfo _ | .quotInfo _ => type

/-- For each constant that `roots` reach, the constants that mention it. One pass for all theorems together. -/
def explore (env : Environment) (roots : Array Name) : Std.HashMap Name (Array Name) := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut usedBy : Std.HashMap Name (Array Name) := {}
  let mut stack := roots
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | continue
    for other in uses info do
      usedBy := usedBy.alter other fun users => some ((users.getD #[]).push name)
      unless seen.contains other do stack := stack.push other
  return usedBy

/-- Everything that reaches `target`. -/
def reaching (usedBy : Std.HashMap Name (Array Name)) (target : Name) : Std.HashSet Name := Id.run do
  let mut next : Std.HashSet Name := {}
  let mut frontier := #[target]
  while !frontier.isEmpty do
    let name := frontier.back!
    frontier := frontier.pop
    for user in usedBy.getD name #[] do
      unless next.contains user do
        next := next.insert user
        frontier := frontier.push user
  return next

/-- The axioms of every name, in one pass over the environment that was imported. -/
def axiomsOf (env : Environment) (names : Array Name) : Std.HashMap Name (Array Name) := Id.run do
  let usedBy := explore env names
  let mut axioms : Array Name := #[]
  for name in usedBy.keys do
    if env.find? name matches some (.axiomInfo _) then
      axioms := axioms.push name
  let reached := axioms.map fun ax => (ax, reaching usedBy ax)
  let mut out : Std.HashMap Name (Array Name) := {}
  for n in names do
    let its := reached.filterMap fun (ax, users) => if users.contains n || n == ax then some ax else none
    out := out.insert n its
  return out

/-- `implemented_by`, `extern`, `unsafe` or `partial` on a definition. -/
def impure? (env : Environment) (name : Name) : Option String :=
  match env.find? name with
  | none => none
  | some info =>
    if let some other := Compiler.getImplementedBy? env name then
      if name.getString! == "ctorIdx" && other == name ++ `_impl then none
      else some s!"is implemented_by {other}"
    else if isExtern env name then some "is extern"
    else if info.isUnsafe then some "is unsafe"
    else if (info matches .opaqueInfo _) && env.contains (Compiler.mkUnsafeRecName name) then some "is partial"
    else none

/-- The definitions of these libraries that the statements are made of by way of others, each once, with the first theorem that speaks of it. -/
def madeOf (env : Environment) (mods : Array Name) (theorems : Array (Name × Expr)) : Array (Name × Name) := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut out := #[]
  for (n, type) in theorems do
    let mut stack := type.getUsedConstants
    while !stack.isEmpty do
      let d := stack.back!
      stack := stack.pop
      if seen.contains d || !ours env mods d then continue
      seen := seen.insert d
      let some info := env.find? d | continue
      -- Nothing is known of what an opaque definition gives, and a proof inside of a definition does nothing when it runs.
      match info with
      | .opaqueInfo _ | .thmInfo _ => continue
      | _ => pure ()
      out := out.push (d, n)
      stack := stack ++ uses info
  return out

/-- Every constant that a statement speaks of. -/
def spoken (type : Expr) : Array Name :=
  type.getUsedConstants

/-- Fail with the lines that say why. -/
def fail (lines : Array String) : IO UInt32 := do
  for line in lines do IO.eprintln line
  return 1

/-- The libraries that are looked at when none is named. -/
def ownLibraries : List String := ["Base", "Facts", "Example", "ReactDom"]

/-- Modules of the libraries, or why they cannot be loaded. -/
def load (libraries : List String) : IO (Except (Array String) (Array Name × Environment)) := do
  initSearchPath (← findSysroot)
  let src : System.FilePath := "lean"
  let libraries := if libraries.isEmpty then ownLibraries else libraries
  let mut missing := #[]
  let mut mods := #[]
  for library in libraries do
    let found ← modulesOf src library
    if found.isEmpty then
      missing := missing.push s!"no modules of {library} under lean/"
    for m in found do
      if !(← built m) then missing := missing.push s!"module {m} is not built"
      mods := mods.push m
  if !missing.isEmpty then return .error missing
  let env ← importModules (mods.map fun m => { module := m }) {}
  return .ok (mods, env)

/-- Load the modules of `libraries` and check their theorems and definitions. -/
def check (libraries : List String) : IO UInt32 := do
  match ← load libraries with
  | .error missing => fail missing
  | .ok (mods, env) => do
    let mut names := #[]
    let mut theorems := #[]
    let mut declared := #[]
    for m in mods do
      let some idx := env.getModuleIdx? m | continue
      for n in env.header.moduleData[idx.toNat]!.constNames do
        match env.find? n with
        | some info =>
          if info.isUnsafe then continue
          match info with
          | .thmInfo info =>
            names := names.push n
            theorems := theorems.push (n, info.type)
          | .defnInfo _ | .opaqueInfo _ =>
            names := names.push n
          | .axiomInfo _ => declared := declared.push n
          | _ => pure ()
        | none => pure ()
    let axs := axiomsOf env names
    let mut bad := declared.map fun n => s!"{n} is an axiom"
    for n in names do
      for a in axs.getD n #[] do
        unless allowed.contains a do
          bad := bad.push s!"{n} rests on axiom {a}"
    for (n, type) in theorems do
      for d in spoken type do
        if ours env mods d then
          if let some why := impure? env d then
            bad := bad.push s!"{n} speaks of {d}, which {why}"
    for (d, n) in madeOf env mods theorems do
      if let some why := impure? env d then
        let line := s!"{n} speaks of {d}, which {why}"
        unless bad.contains line do bad := bad.push line
    if !bad.isEmpty then return ← fail bad
    let seen := names.size
    IO.println s!"{seen} theorems and definitions of {if libraries.isEmpty then ownLibraries else libraries} rest only on propext, Quot.sound and Classical.choice"
    return 0

end Facts.Check.Axioms
