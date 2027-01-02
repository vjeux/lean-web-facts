import Facts.Check.Answers
import Facts.Check.Axioms
import Facts.Check.Browsers
import Facts.Check.Engines
import Facts.Check.Names
import Facts.Check.SameAnswers
import Facts.Check.Specs
import Facts.Check.Written
import Facts.Pages.Waits

/-!
# `facts-check`

`lake exe facts-check same [--page print|button|dom|html] <before.js> <after.js>…` asks for each other script whether it does the same as the first one: in the engine of each browser, and
on a page that waits whatever the visitor clicks and however often. It says so for each, and ends with 1 when the answer is no for one of them. It can say no although they do the same.

With `--page html` the files are whole pages, each an HTML text with its scripts in it. They show the same whatever is clicked and whichever timer or task comes first.

With `--page answers` the scripts get texts from `answer()`, as from a server, and have to show the same whatever these are. A no comes with answers that show a difference (spec 027 FR8).

`lake exe facts-check named [--page print|button|dom|html|answers] <script.js> <other.js>…` is for the tests. The answer has to be yes for a file whose name begins with `same`, no for one with `other`, and for one with
`covered` yes on the pages `dom` and `html`, and no on the others.

`lake exe facts-check answers <page.js>…` asks of a page that gets texts from `answer()`, as from a server, whether some text leads to an error that nobody catches. It says that none does, or
shows the texts that do, or says that it doesn't know (spec 027 FR6). With `--test` the name of a file begins with what it has to say: `never`, `breaks` or `unknown`.

`lake exe facts-check written <page.js>…` says of a page that gets one text from `answer()` what it writes for it, whatever the text is (spec 027 FR9).

`lake exe facts-check stops <file.js>…` asks whether the run of each script stops, as it has to where a browser may have something that the page doesn't know (spec 010 FR9), and says why.
`stops --page html` asks the same of whole pages, with everything that can be clicked there.

`lake exe facts-check engines [--long] <known.md> <folder> <prelude.js>` holds the page that prints against what real engines print for lean-web's collection of programs: the folder
is `tests/profiles` of lean-web, and the prelude `crates/differential/src/prelude.js`. The page has to say what the engine says, or stop, but for the ones in the table of a file
(`tests/engines.md`).

`lake exe facts-check browsers [--long] <folder>` asks the page from HTML thousands of questions, and compares with what real browsers say (`tests/browsers`): it has to say what all of them
say, or to stop. `browsers --join <posts> <folder>` makes the files of that folder from what the browsers have posted.

`lake exe facts-check names <data.json> <names.txt>` prints `lean/Facts/Pages/Names.lean`, which says what browsers have that the pages don't: `data.json` is that of the npm package
`@mdn/browser-compat-data`, and `names.txt` that of `tests/browsers`.

`lake exe facts-check axioms [library…]` loads every module of each library (`Base`, `Facts`, `Example` and `ReactDom` when none is named) and fails when a theorem or a definition rests on an axiom
other than `propext`, `Quot.sound` and `Classical.choice`, when a definition that a theorem's statement speaks of is `implemented_by`, `extern` or `partial`, and when a module
isn't built.

`lake exe facts-check specs [folder] [library…]` fails when a verification plan names a theorem or a definition that is not there. The folder is `specs` when none is named.
-/

open Facts

/-- What the check says of a script in one engine, beside the first one. -/
def answerOf (l : Pages.Loaded) (out : Source) : Bool × String := match l.compare out with
  | .ok n => (true, s!"the same in {n} states")
  | .error (.different what) => (false, s!"another {what}")
  | .error (.stopped why) => (false, s!"no certificate: {why}")
  | .error (.goesOn ..) => (false, "no certificate: a loop goes on and on")
  | .error .goesOnAlone => (false, "no certificate: a loop goes on and on in one of the scripts")

/-- Why the check says no to a script on the page that prints: one of the two stops, or there is a first line that is another one. -/
def whyNot (first out : Source) : String :=
  let each := Engines.engines.map fun (_, p) => match Engines.say budget p first, Engines.say budget p out with
    | .error why, _ => s!"the first script stops: {why}"
    | _, .error why => s!"it stops: {why}"
    | .ok wanted, .ok lines => match (List.range (max wanted.length lines.length)).find? fun i => wanted[i]? != lines[i]? with
      | some i => s!"line {i + 1} is {(lines[i]?.map reprStr).getD "missing"}, and has to be {(wanted[i]?.map reprStr).getD "missing"}"
      | none => "it throws something else"
  "; ".intercalate each.eraseDups

/-- A page on which scripts can be compared: it reads the first one, and says of another one whether it is the same, and more about it. -/
def pageNamed : String → Option (Source → Source → IO (Bool × String))
  | "print" => some fun first =>
    let wanted := Page.results budget first
    fun out => do
      let isSame ← IO.lazyPure fun _ => Page.agree wanted (Page.results budget out)
      return (isSame, if isSame then "the same" else whyNot first out)
  | "button" => some (waiting Click.pages)
  | "dom" => some (waiting Dom.pages)
  | "html" => some (waiting Html.pages)
  | "answers" => some (Answers.compareWith budget)
  | _ => none
where
  waiting (page : Pages) (first : Source) : Source → IO (Bool × String) :=
    let loaded := page.loadAll first
    fun out => do
      let answers ← (loaded.map fun l => Task.spawn fun _ => answerOf l out).mapM fun t => IO.wait t
      return (answers.all (·.1), ", ".intercalate (answers.map (·.2)))

/-- What the name of a test says that the answer has to be on a page. `covered` is for a script that writes something else which the next text covers before the task ends. Where each text is logged,
that is another log. Where one sees the document while the page waits, nobody sees it. -/
def hasToBeTheSame (page path : String) : Option Bool :=
  let name := (path.splitOn "/").getLastD path
  match name.startsWith "same", name.startsWith "other", name.startsWith "covered" with
  | true, _, _ => some true
  | _, true, _ => some false
  | _, _, true => some (page == "dom" || page == "html")
  | _, _, _ => none

/-- Compares scripts with the first one. In a test the name of a file says what the answer has to be (`hasToBeTheSame`). -/
def compare (page first : String) (others : List String) (isTest : Bool) : IO UInt32 := do
  let some answer := pageNamed page | IO.eprintln s!"no page {page}: there are print, button, dom, html and answers"; return 2
  let answer := answer (Source.ofString (← IO.FS.readFile first))
  let mut bad := 0
  for path in others do
    let (isSame, says) ← answer (Source.ofString (← IO.FS.readFile path))
    let isRight := if isTest then hasToBeTheSame page path == some isSame else isSame
    unless isRight do bad := bad + 1
    IO.println s!"{if isTest && !isRight then "WRONG: " else ""}{path}: {if isTest then (says.splitOn "\n").headD "" else says}"
    (← IO.getStdout).flush
  return if bad == 0 then 0 else 1

/-- Whether each of some pages is refused, also beside itself, because its run stops: where a browser may do something that the page doesn't know. -/
def checkPages (files : List String) : IO UInt32 := do
  let mut bad := 0
  let engines := Html.pages.ready
  for path in files do
    let src := Source.ofString (← IO.FS.readFile path)
    let answers ← (engines.map fun load => Task.spawn fun _ => answerOf (load src) src).mapM fun t => IO.wait t
    let stops := answers.all fun (isSame, says) => !isSame && says.startsWith "no certificate"
    unless stops do bad := bad + 1
    IO.println s!"{if stops then "" else "WRONG: "}{path}: {", ".intercalate (answers.map (·.2)).eraseDups}"
    (← IO.getStdout).flush
  return if bad == 0 then 0 else 1

def usage : String :=
  "usage: facts-check same [--page print|button|dom|answers] <before.js> <after.js>…\n       facts-check same --page html <before.html> <after.html>…\n" ++
  "       facts-check named [--page print|button|dom|html|answers] <script.js> <other.js>…\n       facts-check answers [--test] <page.js>…\n" ++
  "       facts-check written <page.js>…\n" ++
  "       facts-check stops [--page html] <file.js>…\n       facts-check engines [--long] <known.md> <folder> <prelude.js>\n       facts-check browsers [--long] <folder>\n" ++
  "       facts-check names <data.json> <names.txt>\n" ++
  "       facts-check axioms [library…]\n       facts-check specs [folder] [library…]"

def run (args : List String) : IO UInt32 := do
  match args with
  | "same" :: "--page" :: page :: first :: others => compare page first others false
  | "same" :: first :: others => compare "print" first others false
  | "named" :: "--page" :: page :: first :: others => compare page first others true
  | "named" :: first :: others => compare "print" first others true
  | "answers" :: "--test" :: files => Answers.answers budget files true
  | "answers" :: files => Answers.answers budget files false
  | "written" :: files => Writes.written budget files
  | "stops" :: "--page" :: "html" :: files => checkPages files
  | "stops" :: files => Engines.checkBrowser budget files
  | ["engines", table, folder, prelude] => Engines.check table folder prelude budget false
  | ["engines", "--long", table, folder, prelude] => Engines.check table folder prelude budget true
  | ["browsers", folder] => Browsers.check folder false
  | ["browsers", "--long", folder] => Browsers.check folder true
  | ["browsers", "--join", posts, folder] => Browsers.join posts folder
  | ["names", data, lists] => Names.write data lists
  | "axioms" :: libraries => Check.Axioms.check libraries
  | "specs" :: folder :: libraries => Check.Specs.check folder libraries
  | ["specs"] => Check.Specs.check "specs" []
  | _ => IO.eprintln usage; return 2

/-- Where a check is answered by one task, others can still be at work, which nobody waits for. When `main` returns, Lean's runtime waits for all of them, and starts no worker any more: two that
wait for tasks which have not begun would wait for ever. So the program ends by itself. -/
def main (args : List String) : IO UInt32 := do
  let code ← run args
  (← IO.getStdout).flush
  (← IO.getStderr).flush
  IO.Process.exit code.toUInt8
