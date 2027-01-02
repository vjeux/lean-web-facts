import Facts.Check.Browsers
import Lean.Data.Json
import Host.Test.State
import Run.Interfaces
import Run.Test262

/-!
# The names that browsers have

`facts-check names <data.json> <names.txt>` writes `Facts/Pages/Names.lean`: which properties the built-in objects have in the browsers beside those of ES2026, what the interfaces of the DOM have,
and what the global object has. They come from two places. MDN's `@mdn/browser-compat-data` knows many browsers and versions: a name counts when one of them has it today, also in a preview or behind a
flag, and also under another name or with a prefix. And `tests/browsers/names.txt` has what Chromium, Firefox and WebKit list themselves, with the names that MDN has no data for.

What lean-web has seen in the engines and MDN doesn't say comes from the lists here.
-/

namespace Facts.Names

open Lean (Json)

def browsers : List String := ["chrome", "chrome_android", "edge", "firefox", "firefox_android", "oculus", "opera", "opera_android", "safari", "safari_ios", "samsunginternet_android",
  "webview_android", "webview_ios"]

/-- What the three browsers list (`Facts.Browsers.names`). -/
abbrev Lists := List Browsers.Has

/-- The names that one of them has on an object. -/
def Lists.of (lists : Lists) (object : String) : List String := lists.flatMap fun h => if h.object == object then h.names else []

/-- Which of some names aren't on this object in all of them, if they have it. -/
def Lists.notInAll (lists : Lists) (object : String) (ofThese : List String) : List String :=
  let here := lists.filter (·.object == object)
  let whoever := (here.flatMap (·.browsers)).eraseDups
  ofThese.filter fun n => !here.isEmpty && whoever.any fun b => !here.any fun h => h.browsers.contains b && h.names.contains n

def fieldsOf : Json → List (String × Json)
  | .obj fields => fields.toList
  | _ => []

def at_ (j : Json) (path : List String) : Json := path.foldl (fun j k => (j.getObjVal? k).toOption.getD .null) j

/-- The name of a feature with a prefix: `webkit` and `audioContext` is `webkitAudioContext`. -/
def prefixed (pre name : String) : String :=
  if (pre.toList.head?.any (·.isUpper)) || name.toList.head?.any (·.isUpper) then pre ++ name else pre ++ name.capitalize

/-- The names under which one of these browsers has a feature today. -/
def namesOf (name : String) (feature : Json) (browsers : List String := browsers) : List String :=
  let support := at_ feature ["__compat", "support"]
  (browsers.flatMap fun b =>
    let entries := match at_ support [b] with
      | .arr es => es.toList
      | .null => []
      | e => [e]
    entries.filterMap fun e => match at_ e ["version_added"], at_ e ["version_removed"] with
      | .str _, .null => some <| match at_ e ["alternative_name"], at_ e ["prefix"] with
        | .str other, _ => other
        | _, .str pre => prefixed pre name
        | _, _ => name
      | _, _ => none).eraseDups

/-- Entries that only the scripts of a browser's extensions have. -/
def ofExtensions : List String := ["browser"]

/-- The names that the members of an object or an interface have. An event has an attribute for its handler, and the other entries with such characters speak of something else than a name. -/
def membersOf (j : Json) (browsers : List String := browsers) : List String :=
  (fieldsOf j).flatMap fun (k, v) =>
    if k == "__compat" || ofExtensions.contains k then []
    else if k.endsWith "_event" then (namesOf k v browsers).map fun _ => "on" ++ (k.dropEnd 6).toString
    else if k.endsWith "_static" then namesOf (k.dropEnd 7).toString v browsers
    else if k.toList.all fun c => c.isAlphanum || c == '$' then namesOf k v browsers
    else []

/-- Which of some names the data has an entry for that says that one of the browsers hasn't it, on a desktop or on a phone. -/
def notEverywhere (entries : List Json) (ofThese : List String) : List String :=
  let all := ["chrome", "chrome_android", "edge", "firefox", "firefox_android", "safari", "safari_ios"]
  ofThese.filter fun n => entries.any fun j => [n, n ++ "_static"].any fun k => match at_ j [k, "__compat"] with
    | .null => false
    | _ => all.any fun b => !(namesOf n (at_ j [k]) [b]).contains n

def words (s : String) : List String := (s.splitOn " ").filter (· != "")

/-- Entries of the data that are no properties of the built-in object, or that ES2026 has under another name or on the instances. -/
def ofTheData : List (String × String) := [("Function", "arguments caller displayName length name"), ("Error", "cause"), ("AggregateError", "errors"), ("RegExp", "lastIndex n"),
  ("TypedArray", "BYTES_PER_ELEMENT name"), ("Object", "proto defineGetter defineSetter lookupGetter lookupSetter")]

/-- What lean-web has seen in the engines beside that (`docs/open-points.md` there, §10.3). -/
def seen : List (String × String) := [("RegExp", "$_ $& $+ $` $' $* $1 $2 $3 $4 $5 $6 $7 $8 $9 multiline"), ("Error", "prepareStackTrace"), ("Atomics", "wake"),
  ("FinalizationRegistry", "cleanupSome"), ("Reflect", "parse"), ("DataView", "BYTES_PER_ELEMENT"), ("Math", "toSource"), ("JSON", "toSource")]

/-- Global names that the data doesn't have as such. -/
def otherGlobals : List String := words <|
  "Audio Image Option NodeFilter WebAssembly GPUBufferUsage GPUColorWrite GPUMapMode GPUShaderStage GPUTextureUsage InstallTrigger chrome defaultStatus defaultstatus navigate netscape " ++
  "offscreenBuffering openDatabase safari sidebar webkit webkitAudioContext webkitCancelAnimationFrame webkitRequestAnimationFrame clientInformation " ++
  "onselectstart onwebkitanimationend onwebkitanimationiteration onwebkitanimationstart onwebkittransitionend onunhandledrejection onrejectionhandled onslotchange onsecuritypolicyviolation " ++
  "TEMPORARY PERSISTENT addEventListener removeEventListener dispatchEvent when"

section
open Ecma Ecma.Notation

def textOf (s : Utf16) : String := .ofList (Host.Test.characters s.units)

/-- The String keys of an intrinsic object of ES2026. -/
def ofTheStandard (object : String) : List String :=
  match Ecma.Gen.Es2026.AnnexB.program.intrinsics.find? (Name.ofString object) with
  | some o => o.properties.filterMap fun p => key p
  | none => []
where
  key : PropertyDef → Option String
    | .data (.string s) .. | .accessor (.string s) .. => some (textOf s)
    | .only _ _ p => key p
    | _ => none

def ofText (t : List Nat) : String := .ofList (t.map Char.ofNat)

def isUnforgeable (es : List Web.Idl.Extended) : Bool := es.any fun e => ofText e.name == "LegacyUnforgeable"

/-- What a window has and can't get rid of (Web IDL §3.7.6, `[LegacyUnforgeable]`), and names of single browsers and of old standards, which MDN has no data for. -/
def fixedGlobals : List String :=
  let declared := Web.Gen.Latest.declared.flatten.flatMap fun
    | .holder part => if ofText part.identifier == "Window" then (part.members.filter fun m => isUnforgeable m.extended).map fun m => ofText m.identifier else []
    | _ => []
  declared ++ words "chrome netscape safari sidebar webkit InstallTrigger NaN Infinity undefined"

/-- What the texts of the page with a DOM declare. -/
def declared : List Web.Idl.Definition :=
  (Web.Gen.Latest.declared.filter fun ds => ds.any fun
    | .holder part => !part.isPartial && ["DOMException", "Event", "Window", "URL", "TextEncoder"].any fun n => part.identifier.is (Run.Interfaces.textOfString n)
    | _ => false).flatten

/-- The interfaces among them, with what has no instances, and the classes of a click. -/
def interfaces : List String :=
  (declared.filterMap fun
    | .holder part => if part.isPartial || part.kind == .mixin then none else some (ofText part.identifier)
    | _ => none) ++ ["UIEvent", "MouseEvent", "PointerEvent"]

/-- The names that a member gives an interface (Web IDL §3.7). -/
def namesOfMember (m : Web.Idl.Member) : List String := match m.kind with
  | .constructor _ => []
  | .stringifier => ["toString"]
  | .iterable .. => words "entries forEach keys values"
  | .asyncIterable .. => words "entries keys values"
  | .maplike _ _ readOnly => words "entries forEach get has keys size values" ++ if readOnly then [] else words "clear delete set"
  | .setlike _ readOnly => words "entries forEach has keys size values" ++ if readOnly then [] else words "add clear delete"
  | .attribute _ _ _ stringifier _ => ofText m.identifier :: if stringifier then ["toString"] else []
  | .constant .. | .operation .. => if m.identifier.isEmpty then [] else [ofText m.identifier]

/-- The interfaces that one inherits from, by the texts. -/
def above (interface : String) : List String := go 20 interface
where
  go : Nat → String → List String
    | 0, _ => []
    | n + 1, i =>
      let parents := declared.filterMap fun
        | .holder part => if !part.isPartial && ofText part.identifier == i then part.inherits.map ofText else none
        | _ => none
      parents.flatMap fun p => p :: go n p

/-- The names that the texts declare for an interface, with its mixins. -/
def membersByTheTexts (interface : String) (which : Web.Idl.Member → Bool := fun _ => true) : List String :=
  let mixins := declared.filterMap fun | .includes i m _ => if ofText i == interface then some (ofText m) else none | _ => none
  declared.flatMap fun
    | .holder part => if (interface :: mixins).contains (ofText part.identifier) then (part.members.filter which).flatMap namesOfMember else []
    | _ => []

/-- Those of them that are on the interface or its prototype. What an object has itself (`[LegacyUnforgeable]`) isn't, nor is any member of a global object. -/
def membersOfThePrototype (interface : String) : List String :=
  if ["Window", "NodeFilter"].contains interface then [] else membersByTheTexts interface fun m => !isUnforgeable m.extended

end

/-- Names in lines of a String literal. -/
def lines (names : List String) : String := Id.run do
  let mut out := "\"\\\n  "
  let mut width := 2
  for n in names do
    if width + n.length > 170 then
      out := out ++ "\\\n  "
      width := 2
    out := out ++ n ++ " "
    width := width + n.length + 1
  return out ++ "\""

def sorted (names : List String) : List String := names.eraseDups.toArray.qsort (· < ·) |>.toList

/-- The file, from the data and the browsers' lists. -/
def file (data : Json) (lists : Lists) : String := Id.run do
  let version := (at_ data ["__meta", "version"]).getStr?.toOption.getD "?"
  let day := ((at_ data ["__meta", "timestamp"]).getStr?.toOption.getD "?").take 10
  let mut out := s!"import Ecma.Notation.Name\n\n/-!\n# The names that browsers have\n\nMade by `lake exe facts-check names` from MDN's `@mdn/browser-compat-data` {version} of {day} (CC0), and from `tests/browsers/names.txt`.\n" ++
    "Do not edit: `Facts/Check/Names.lean` says what is in it.\n-/\n\nnamespace Facts.Names\n\nopen Ecma\n\n/-- What the browsers have on a built-in object, or on what its instances inherit from, beside what ES2026 says. -/\n" ++
    "def ofBuiltIns : List (Name × String) := ["
  let builtins := at_ data ["javascript", "builtins"]
  let mut first := true
  for (object, j) in fieldsOf builtins do
    let standard := ofTheStandard object ++ ofTheStandard (object ++ ".prototype")
    let others := (ofTheData.filter (·.1 == object)).flatMap fun (_, s) => words s
    let isThere := !standard.isEmpty || object == "Atomics"
    let names := sorted ((membersOf j ++ lists.of object).filter (fun n => !standard.contains n && !others.contains n && n != object) ++ (seen.filter (·.1 == object)).flatMap fun (_, s) => words s)
    if isThere && !names.isEmpty then
      out := out ++ (if first then "" else ",") ++ s!"\n  (n%\"{object}\", \"{" ".intercalate names}\")"
      first := false
  out := out ++ "]\n\n/-- What an interface has in the browsers. -/\ndef ofInterfaces : List (Name × String) := ["
  first := true
  let api := at_ data ["api"]
  -- Every event that comes to an element comes to its document and the window, too, and both have an attribute for it.
  let handlers := (fieldsOf api).flatMap fun (i, j) => if i == "Window" || i == "Element" || i.startsWith "HTML" || i.startsWith "SVG" then (membersOf j).filter (·.startsWith "on") else []
  let withHandlers := words "Document HTMLElement SVGElement MathMLElement HTMLBodyElement HTMLFrameSetElement"
  let inherited (i : String) : List String := let here := membersByTheTexts i; let up := (above i).flatMap membersByTheTexts; (lists.of i).filter fun n => up.contains n && !here.contains n
  for i in sorted interfaces do
    let names := sorted ((lists.of i).filter (fun n => !(inherited i).contains n) ++ membersOf (at_ api [i]) ++ (if withHandlers.contains i then handlers else []) ++ membersByTheTexts i)
    unless names.isEmpty do
      out := out ++ (if first then "" else ",") ++ s!"\n  (n%\"{i}\", {lines names})"
      first := false
  out := out ++ "]\n\n/-- What a browser has on an interface itself, and lean-web's texts declare for one that it inherits from. Only a script that asks for an object's own properties sees it. -/\ndef alsoOn : List (Name × String) := ["
  first := true
  for i in sorted interfaces do
    let names := sorted (inherited i)
    unless names.isEmpty do
      out := out ++ (if first then "" else ",") ++ s!"\n  (n%\"{i}\", \"{" ".intercalate names}\")"
      first := false
  out := out ++ "]\n\n/-- What lean-web's texts declare for an interface, and not all of the browsers have. -/\ndef lacking : List (Name × String) := ["
  first := true
  for i in sorted interfaces do
    let names := sorted (notEverywhere [at_ api [i]] (membersByTheTexts i) ++ lists.notInAll i (membersOfThePrototype i))
    unless names.isEmpty do
      out := out ++ (if first then "" else ",") ++ s!"\n  (n%\"{i}\", {lines names})"
      first := false
  let globals := (fieldsOf api).flatMap (fun (i, j) => if i.toList.all (·.isAlphanum) then namesOf i j else []) ++ membersOf (at_ api ["Window"]) ++ handlers ++
    (fieldsOf builtins).flatMap fun (o, j) => namesOf o j
  let ofTheTexts := interfaces ++ membersByTheTexts "Window"
  return out ++ s!"]\n\n/-- What a script can't declare again, or of which nobody knows it. -/\ndef fixed : String := \"{" ".intercalate (sorted fixedGlobals)}\"\n" ++
    s!"\n/-- What the global object of a browser has, or inherits. -/\ndef ofTheGlobal : String := {lines (sorted (globals ++ otherGlobals ++ ofTheTexts ++ lists.of "window"))}\n\n" ++
    s!"/-- What lean-web's texts give the global object, and not all of the browsers have. -/\ndef lackingGlobals : String := {lines (sorted (notEverywhere [api, at_ api ["Window"]] ofTheTexts ++ lists.notInAll "window" ofTheTexts))}\n\nend Facts.Names\n"

def write (path lists : String) : IO UInt32 := do
  match Json.parse (← IO.FS.readFile path) with
  | .error why => IO.eprintln s!"{path}: {why}"; return 1
  | .ok data => IO.print (file data (Browsers.names (← IO.FS.readFile lists))); return 0

end Facts.Names
