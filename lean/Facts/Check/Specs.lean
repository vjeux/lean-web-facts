import Facts.Check.Axioms

/-!
# Names that a verification plan uses

`facts-check specs [folder]` reads every `specs/**/*.md` (or `folder`) and fails when a name that a verification plan has in code, as `theorem Facts…`, `def Facts…` or
`structure Facts…`, is not there. What stands behind a `TODO`, up to the next `;` or the end of the cell, is still to be proved, and is not looked at. Libraries may be given after
the folder.
-/

open Lean

namespace Facts.Check.Specs

/-- The words that stand in front of a name. -/
def kinds : List String := ["theorem ", "def ", "inductive ", "abbrev ", "structure ", "class ", "instance "]

/-- The name that a piece of code in a verification plan gives: `theorem Facts.step_goes`. One with a `*` stands for several, and says none. -/
def nameOf (code : String) : Option Name := do
  let kind ← kinds.find? fun kind => code.startsWith kind
  let name := ((code.drop kind.length).takeWhile fun c => c.isAlphanum || c == '.' || c == '_' || c == '\'').toString
  if (["Base.", "Facts.", "Example.", "ReactDom.", "ReactFiles."].any fun library => name.startsWith library) && !name.endsWith "." then some name.toName else none

/-- The names of a part that `;` ends, with what is still to be proved left out: that is every name behind a `TODO`. -/
def namesInPart (part : String) : Array Name :=
  let (_, out) := (part.splitOn "`").foldl (init := ((false, false), #[])) fun ((isCode, isToDo), out) piece =>
    if isCode then ((false, isToDo), if isToDo then out else out ++ (nameOf piece).toArray)
    else ((true, isToDo || (piece.splitOn "TODO").length > 1), out)
  out

/-- The names of one line of a verification plan. -/
def namesInLine (line : String) : Array Name :=
  (line.splitOn "|").foldl (init := #[]) fun all cell => (cell.splitOn ";").foldl (init := all) fun all part => all ++ namesInPart part

/-- The verification plan of a spec, or the whole file when there is none. -/
def planOf (text : String) : String :=
  match text.splitOn "## Verification plan" with
  | _ :: plan :: _ =>
    match plan.splitOn "\n## " with
    | body :: _ => body
    | [] => plan
  | _ => text

/-- Names of a markdown file. -/
def namesIn (text : String) : Array Name :=
  (planOf text).splitOn "\n" |>.foldl (init := #[]) fun all line => all ++ namesInLine line

/-- Every markdown file under `root`. -/
def markdown (root : System.FilePath) : IO (Array System.FilePath) := do
  if !(← root.isDir) then
    if root.extension == some "md" then return #[root]
    return #[]
  let mut stack := #[root]
  let mut out := #[]
  while !stack.isEmpty do
    let dir := stack.back!
    stack := stack.pop
    for entry in (← dir.readDir) do
      if ← entry.path.isDir then
        stack := stack.push entry.path
      else if entry.path.extension == some "md" then
        out := out.push entry.path
  return out

/-- Whether `n` is a theorem or a definition of `env`. -/
def present (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.thmInfo _) | some (.defnInfo _) | some (.inductInfo _) | some (.opaqueInfo _) => true
  | _ => false

/-- Read `folder` and check the names of `libraries`. The library `ReactFiles` takes long to build. So its names are only counted when nobody names it. -/
def check (folder : String) (libraries : List String) : IO UInt32 := do
  match ← Facts.Check.Axioms.load libraries with
  | .error missing => Facts.Check.Axioms.fail missing
  | .ok (_, env) => do
    let files ← markdown folder
    let mut missing := #[]
    let mut (seen, later) := (0, 0)
    for path in files do
      for n in namesIn (← IO.FS.readFile path) do
        if n.getRoot == `ReactFiles && !libraries.contains "ReactFiles" then later := later + 1; continue
        seen := seen + 1
        unless present env n do
          missing := missing.push s!"{path}: {n} is not a theorem or a definition"
    if !missing.isEmpty then return ← Facts.Check.Axioms.fail missing
    IO.println s!"{seen} names of {files.size} files are theorems or definitions"
    if later != 0 then IO.println s!"{later} names of `ReactFiles` weren't looked at: `lake build ReactFiles`, and then `lake exe facts-check specs specs Facts Example ReactDom ReactFiles`"
    return 0

end Facts.Check.Specs
