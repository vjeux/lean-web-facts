import Facts.Pages.ClickHost
import Facts.Pages.Compare
import Facts.Pages.DomHost
import Facts.Pages.HtmlHost

/-!
# The pages that wait

What two scripts can be compared on: the page with a button, which is written by hand, and the one on lean-web's DOM. Two whole pages, each from its HTML text, can be compared as well.
-/

namespace Facts

/-- The page with a button in the engine of each browser. What its host keeps has no addresses in it. -/
def Click.pages : Pages where
  watch p hp := Click.watch p hp (Click.program p).plain rfl
  copies _ _ := { values := fun _ => [], withValues := fun _ _ => {}, rest := fun _ => 0, taken := fun _ => {} }

/-- Two scripts can stand for each other on the page with a button: in the engine of each browser and however often the visitor clicks they show the same,
in the same order, and no run of either ends because the model gives up. -/
def Click.Same (src out : Source) : Prop :=
  ∀ p ∈ Page.browsers, (Click.page p).Interchangeable ((Click.page p).start src) ((Click.page p).start out)

/-- spec 030 FR13: what the check says yes to can stand for the given script, however often the visitor clicks. -/
theorem Click.check_sound {src out : Source} (h : Pages.agrees (Click.pages.loadAll src) out = true) : Click.Same src out := Pages.agrees_sound h

/-- A task at a port with another value for what it does, and its port at the address of an object. -/
def letterWith {M : Ecma.Model} (l : Web.Letter M) (item port : Ecma.Value M) : Web.Letter M :=
  { l with item, box := { l.box with port := match port with | .obj r => r | _ => l.box.port } }

/-- The addresses of objects. -/
def objectsOf {S : Ecma.Sorts} (vs : List (Ecma.Val S)) : List Ecma.Ref := vs.filterMap fun | .obj r => some r | _ => none

/-- The page on lean-web's DOM in the engine of each browser. While it waits, what its host keeps has the address of the document in it and no other. -/
def Dom.pages : Pages where
  watch p hp := Dom.watch p hp (Dom.made p) rfl
  copies _ _ :=
    { values := fun s => s.documents.map .obj
      withValues := fun vs s => { s with documents := objectsOf vs, ledger := { s.ledger with effects := [], errors := [] } }
      rest := fun s => mixHash (mixHash (hash s.clock) (hash s.made)) (mixHash (hash s.ledger.causes) (hash s.ledger.current))
      taken := fun s => { s with ledger := { s.ledger with effects := [], errors := [] } } }

/-- Two scripts can stand for each other on this page: in the engine of each browser, whatever the visitor clicks and however often, the document looks the same and the same errors
are reported, and no run of either ends because the model gives up. -/
def Dom.Same (src out : Source) : Prop :=
  ∀ p ∈ Page.browsers, (Dom.scriptRun (Dom.made p)).Interchangeable ((Dom.scriptRun (Dom.made p)).start src) ((Dom.scriptRun (Dom.made p)).start out)

/-- spec 030 FR13: what the check says yes to can stand for the given script, whatever the visitor clicks and however often. -/
theorem Dom.check_sound {src out : Source} (h : Pages.agrees (Dom.pages.loadAll src) out = true) : Dom.Same src out := Pages.agrees_sound h

/-- A page from its HTML text in the engine of each browser. While it waits, what its host keeps has the tasks, the messages at the ports and the timers in it that wait, each with what it does,
and the address of the document. A page can be clicked before it is loaded, and while a timer waits or is due, so it has more states than its script has. -/
def Html.pages : Pages where
  mostStates := 256
  watch p hp := Html.watch p hp (Html.made p) rfl
  copies _ _ :=
    { values := fun s => s.tasks.map (·.item) ++ s.mail.map (·.item) ++ s.mail.map (fun l => .obj l.box.port) ++ s.parallel.map (·.item) ++ s.documents.map .obj
      withValues := fun vs s =>
        let mail := vs.drop s.tasks.length
        let ports := mail.drop s.mail.length
        let parallel := ports.drop s.mail.length
        { s with
          tasks := (s.tasks.zip vs).map fun (t, item) => { t with item }
          mail := (s.mail.zip (mail.zip ports)).map fun (l, item, port) => letterWith l item port
          parallel := (s.parallel.zip parallel).map fun (p, item) => { p with item }
          documents := objectsOf (parallel.drop s.parallel.length)
          ledger := { s.ledger with effects := [], errors := [] } }
      rest := fun s =>
        let waits : Web.Waiting → UInt64
          | .timer ordering start milliseconds => mixHash (hash ordering.units) (mixHash (hash start) (hash milliseconds))
          | .request method url => mixHash 1 (mixHash (hash method.units) (hash url.units))
          | .time => 2
          | .user => 3
          | .task after => mixHash 4 (hash after)
        let work := s.tasks.foldl (fun h t => mixHash h (mixHash (hash t.source) (hash t.made))) 5
        let work := s.mail.foldl (fun h l => mixHash h (mixHash (hash l.made) (mixHash (hash l.box.enabled) (hash l.box.shipped)))) work
        let work := s.parallel.foldl (fun h p => mixHash h (mixHash (mixHash (hash p.source) (hash p.id)) (mixHash (hash p.since) (waits p.waiting)))) work
        mixHash work (mixHash (mixHash (hash s.clock) (hash s.made)) (mixHash (hash s.ledger.causes) (hash s.ledger.current)))
      taken := fun s => { s with ledger := { s.ledger with effects := [], errors := [] } } }

/-- Two HTML texts can stand for each other: in the engine of each browser, whatever the visitor clicks, whichever timer fires first and however often, the document looks the same and the same
errors are reported, and no run of either ends because the model gives up. -/
def Html.Same (before after : Source) : Prop :=
  ∀ p ∈ Page.browsers, (Html.scriptRun (Html.made p)).Interchangeable ((Html.scriptRun (Html.made p)).start before) ((Html.scriptRun (Html.made p)).start after)

/-- spec 027 FR3, spec 030 FR13: what the check says yes to can stand for the given page, whatever happens and however often. -/
theorem Html.check_sound {before after : Source} (h : Pages.agrees (Html.pages.loadAll before) after = true) : Html.Same before after := Pages.agrees_sound h

end Facts
