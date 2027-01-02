import Facts.Pages.Certify
import Facts.Pages.Html
import Facts.Pages.Names

/-!
# What real browsers say

`tests/browsers` has questions, such as `document.createElement("p").title`, and what Chromium, Firefox and WebKit say to each of them. `facts-check browsers` asks the page from HTML the same
ones. It has to say what all three say, or to stop: a script whose answer is another one in some browser would be taken for one that shows this (spec 010 FR9).

There are also the names of all properties that the objects of the web have in these browsers. The page has to know each of them, so that it stops where a script asks for one that it doesn't have:
`Names.lean` is made from that list.
-/

namespace Facts.Browsers

open Ecma Ecma.Machine Ecma.Notation

def browsers : List String := ["chromium", "firefox", "webkit"]

/-! ## The files -/

/-- A question, and what the browsers say: one answer, or that of each when they differ. -/
structure Question where
  script : String
  answers : List String

/-- A line that begins with two spaces is a question: what stands there comes behind the last line that begins without, and where nothing stands that line is the question. Then there are ` = ` and
the answer, or the answers of all browsers with ` | ` between them. -/
def questions (text : String) : List Question := Id.run do
  let mut object := ""
  let mut out := []
  for line in text.splitOn "\n" do
    if line.startsWith "  " then
      match (line.drop 1).toString.splitOn " = " with
      | member :: answer :: more => out := ⟨object ++ member.trimAscii.toString, (" = ".intercalate (answer :: more)).splitOn " | "⟩ :: out
      | _ => pure ()
    else if !line.startsWith "#" then object := line
  return out.reverse

/-- The names of one object, and the browsers that have them there. -/
structure Has where
  object : String
  browsers : List String
  names : List String

def wordsOf (s : String) : List String := (s.splitOn " ").filter (· != "")

/-- The names that the browsers have. Behind the name of an object come lines with names: those that all browsers have, and those of some behind their names and a colon. A line with four spaces
goes on with the last one. -/
def names (text : String) : List Has := Id.run do
  let mut object := ""
  let mut who := browsers
  let mut out := []
  for line in text.splitOn "\n" do
    if line.startsWith "  " then
      if !line.startsWith "    " then who := browsers
      let words := match line.splitOn ":" with
        | [some_, words] => (some_.splitOn ",", wordsOf words)
        | _ => ([], wordsOf line)
      if !words.1.isEmpty then who := words.1.map fun b => b.trimAscii.toString
      out := ⟨object, who, words.2⟩ :: out
    else if !line.startsWith "#" && line != "" then object := line
  return out.reverse

/-! ## Joining what three browsers say

`tests/browsers/ask.html` shows what one browser says: who it is, a line for each object with its names, `---`, and the questions with its answers. -/

/-- Names in lines, each with some spaces before. -/
def inLines (first more : String) (names : List String) : String := Id.run do
  let mut out := first
  let mut width := first.length
  for n in names do
    if width + n.length > 170 then
      out := out ++ "\n" ++ more
      width := more.length
    out := out ++ " " ++ n
    width := width + n.length + 1
  return out ++ "\n"

def sorted (names : List String) : List String := names.eraseDups.toArray.qsort (· < ·) |>.toList

/-- Joins the lines with the names of three browsers. -/
def joinNames (of_ : List (String × List String)) : String := Id.run do
  let tables : List (String × Std.HashMap String (List String)) := of_.map fun (b, lines) =>
    (b, lines.foldl (fun m line => match wordsOf line with | o :: ns => m.insert o ns | [] => m) {})
  let objects := "window" :: (sorted (tables.flatMap fun (_, m) => m.toList.map (·.1))).filter (· != "window")
  let mut out := ""
  for o in objects do
    let mut groups : List (List String × List String) := []
    let here := tables.map fun (b, m) => (b, Std.HashSet.ofList (m.getD o []))
    for n in sorted (tables.flatMap fun (_, m) => m.getD o []) do
      let who := (here.filter fun (_, ns) => ns.contains n).map (·.1)
      groups := match groups.find? (·.1 == who) with
        | some _ => groups.map fun (w, ns) => if w == who then (w, n :: ns) else (w, ns)
        | none => groups ++ [(who, [n])]
    unless groups.isEmpty do
      out := out ++ o ++ "\n"
      for (who, ns) in groups do
        out := out ++ inLines (if who == browsers then " " else s!"  {", ".intercalate who}:") "   " ns.reverse
  return out

/-- Joins the lines with the answers of three browsers. -/
def joinAnswers (of_ : List (List String)) : Except String String := do
  let first :: more := of_ | throw "no browser"
  let others := more.map List.toArray
  let mut out := ""
  for (line, i) in first.zipIdx do
    if line.startsWith "  " then
      let all := line :: others.map fun lines => lines[i]?.getD ""
      let parts := all.map fun l => l.splitOn " = "
      let question := (parts.head?.bind (·.head?)).getD ""
      unless parts.all (·.head? == some question) do throw s!"not the same question in all browsers: {all}"
      let answers := parts.map fun p => " = ".intercalate (p.drop 1)
      if answers.any fun a => (a.splitOn " | ").length > 1 then throw s!"an answer with a bar: {all}"
      out := out ++ s!"{question} = {if answers.all (· == answers.headD "") then answers.headD "" else " | ".intercalate answers}\n"
    else out := out ++ line ++ "\n"
  return (out.dropEndWhile (· == '\n')).toString ++ "\n"

/-- Writes `names.txt` and `answers.txt` from the files that the browsers' answers were put into, `chromium.txt` and so on. The lines at the head of both that begin with `#` stay, up to the first
empty one. -/
def join (posts folder : String) : IO UInt32 := do
  let mut names := []
  let mut answers := []
  let head (file : String) : IO String := return "\n".intercalate (((← IO.FS.readFile s!"{folder}/{file}").splitOn "\n").takeWhile (·.startsWith "#"))
  let (ofNames, ofAnswers) := (← head "names.txt", ← head "answers.txt")
  for b in browsers do
    let text ← IO.FS.readFile s!"{posts}/{b}.txt"
    let [first, second] := text.splitOn "\n---\n" | IO.eprintln s!"{b}.txt has no line with ---"; return 1
    let _ :: lines := first.splitOn "\n" | return 1
    names := names ++ [(b, lines)]
    answers := answers ++ [(second.splitOn "\n").dropWhile (·.startsWith "#")]
  match joinAnswers answers with
  | .error why => IO.eprintln why; return 1
  | .ok text =>
    IO.FS.writeFile s!"{folder}/names.txt" (ofNames ++ "\n\n" ++ joinNames names)
    IO.FS.writeFile s!"{folder}/answers.txt" (ofAnswers ++ "\n\n" ++ text.dropWhile (· == '\n'))
    return 0

/-! ## Asking the page -/

/-- The page on which each question is asked. `ask.html` has the same text. -/
def page : String := "<!doctype html><title>S</title><body><p id=p>x</p>"

/-- The script for a question, as `ask.html` has it. `prelude.js` has the functions that it uses. -/
def asking (prelude question : String) : String := "(() => { " ++ prelude ++ "\ntry { return say(" ++ question ++ "); } catch (e) { return \"throws \" + e.name; } })()"

/-- `Browsers.Ask ( _realm_, _sourceText_ )`: a script runs in a task of its own, and what its last statement gives is what this returns. -/
def askAlg : Alg := Host.Test.operation n%"Browsers.Ask" [n%"realm", n%"sourceText"] [
  .set 1 Run.Interfaces.runningTask Run.Interfaces.newTask,
  .let_ 2 n%"script" (.call n%"CreateAClassicScript" [.var n%"sourceText", .field (.var n%"realm") n%"HostDefined",
    .field (.field (.field (.var n%"realm") n%"GlobalObject") n%"associated Document") n%"URL", .call n%"TheDefaultScriptFetchOptions" []]),
  .let_ 3 n%"result" (.call n%"RunAClassicScript" [.var n%"script"]),
  .set 4 Run.Interfaces.runningTask (.lit .null),
  .return_ 5 (.field (.var n%"result") n%"Value")]

/-- What the page says to a question, or why it says nothing. -/
inductive Answer where
  | says (s : String)
  | stops (why : String)

section
variable {p : EcmaEngine.Profile}

/-- The program of the page, with the steps that ask it something. -/
def made (p : EcmaEngine.Profile) : Html.Made p :=
  let whole := (Html.whole p).map fun P => { P with algs := .ofEntries ((askAlg.id, askAlg) :: P.algs.toList) }
  let program := Dom.programOf whole
  let source := Html.sourceOf whole
  { program, source, opened := Html.opened p program source }

/-- The page goes on until only the visitor could do something: it is loaded then. -/
def goOn (m : Html.Made p) : Nat → Config (Page.M p) (Html.H p m.program m.source) → Option (Config (Page.M p) (Html.H p m.program m.source))
  | 0, _ => none
  | n + 1, c => match run 1000000000 m.program (Html.H p m.program m.source) c [] with
    | .needsChoice d => match Web.State.offers d.host with
      | [] => some d
      | what :: _ => match step m.program (Html.H p m.program m.source) d with
        | .needs _ next => (next what).bind (goOn m n)
        | _ => none
    | _ => none

/-- What the loaded page says to the script of a question. -/
def ask (m : Html.Made p) (c : Config (Page.M p) (Html.H p m.program m.source)) (script : String) : Answer :=
  match m.opened with
  | none => .stops "no window"
  | some (realm, _) => match activate m.program askAlg.id [realm, .str ((Page.M p).strOfUnits (Source.ofString script))] c.store with
    | .error why => .stops (Certify.describe why)
    | .ok (frame, σ) => match run 1000000000 m.program (Html.H p m.program m.source) { c with frames := [frame], store := σ } [] with
      | .done (.str s) _ _ => .says (Web.text s)
      | .done .. => .stops "no text"
      | .stop why d _ => .stops s!"{Certify.describe why} {Certify.whereIs d.frames}"
      | .needsChoice d => .stops s!"a choice {Certify.whereIs d.frames}"
      | .outOfSteps .. => .stops "too many steps"

end

/-- The names that the browsers have and the page doesn't know: it would say that they are missing. -/
def unknownNames (all : List Has) : List String :=
  let known : Std.HashMap String (Std.HashSet String) := .ofList (("window", .ofList (wordsOf Names.ofTheGlobal)) :: Names.ofInterfaces.map fun (i, s) =>
    (Name.toString i, .ofList (wordsOf s ++ (Names.alsoOn.filter (·.1 == i)).flatMap fun (_, s) => wordsOf s)))
  all.flatMap fun h => match known[h.object]? with
    | some here => (h.names.filter fun n => !here.contains n).map fun n => s!"{h.object}.{n}, which {" and ".intercalate h.browsers} have"
    | none => []

/-- The number of questions that the page has to answer, which stands at the head of the file. -/
def leastOf (text : String) : Nat := ((text.splitOn "\n").findSome? fun l => (l.dropPrefix? "# The page answers ").bind fun r => (r.toString.takeWhile (·.isDigit)).toNat?).getD 0

/-- Asks the page all questions of a folder. It fails when the page says something else than all three browsers, when they have a name that it doesn't know, and when it answers another number of
questions than the file says. -/
def check (folder : String) (isLong : Bool) : IO UInt32 := do
  let unknown := unknownNames (names (← IO.FS.readFile s!"{folder}/names.txt"))
  for n in unknown do IO.println s!"NOT KNOWN: {n}"
  let prelude := "\n".intercalate (((← IO.FS.readFile s!"{folder}/prelude.js").splitOn "\n").filter fun l => !l.startsWith "//")
  let text ← IO.FS.readFile s!"{folder}/answers.txt"
  let all := questions text
  let m := made .v8
  let some c := goOn m 100 (Html.start m (Source.ofString page)) | IO.eprintln "the page isn't loaded"; return 1
  let many := 100
  let jobs := (List.range many).map fun k => Task.spawn fun _ => (all.zipIdx.filter fun (_, i) => i % many == k).map fun (q, i) => (i, q, ask m c (asking prelude q.script))
  let answers := (jobs.flatMap Task.get).toArray.qsort fun a b => a.1 < b.1
  let mut same := 0
  let mut stops := 0
  let mut bad := 0
  for (_, q, a) in answers do
    match a with
    | .stops why =>
      stops := stops + 1
      if isLong then IO.println s!"stops: {q.script}: {why}"
    | .says ours =>
      if q.answers == [ours] then same := same + 1 else
        bad := bad + 1
        IO.println s!"SAYS SOMETHING ELSE: {q.script}\n  the browsers: {" | ".intercalate q.answers}\n  the page:     {ours}"
  let least := leastOf text
  unless same == least do IO.println s!"{folder}/answers.txt says that the page answers {least}"
  IO.println s!"{all.length} questions: the page says to {same} what all browsers say, {bad} times something else, and {stops} runs stop"
  return if bad == 0 && unknown.isEmpty && same == least then 0 else 1

end Facts.Browsers
