import Facts.Web.Tasks

/-!
# Texts, domains and the page that is opened, with unknowns

Operations of a page that make a value of texts or byte sequences, and the one that gives the tree of the page's HTML. An unknown is refused wherever one of these looks at it
(spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## The tree of a page -/

theorem attributeRecords_makes (h : Fills M F R) : ∀ as : List (Utf16 × Utf16), MakesAlike R (List.map F.val) (Web.attributeRecords as) (Web.attributeRecords as)
  | [] => .pure []
  | (name, value) :: as => by
    have same : (Web.attributeRecords ((name, value) :: as) : Web.Bindings.Make M (List (Value M))) =
        Web.Bindings.record [(n%"name", .str (M.strLit name)), (n%"value", .str (M.strLit value))] >>= fun r => Web.attributeRecords as >>= fun rs => Pure.pure (r :: rs) := rfl
    rw [same]
    exact (record_makes h [(_, .str _), (_, .str _)]).bind fun r => (attributeRecords_makes h as).bind fun rs => .pure (r :: rs)

mutual
theorem nodeRecord_makes (h : Fills M F R) : ∀ n : Web.PageNode, MakesAlike R F.val (Web.nodeRecord n) (Web.nodeRecord n)
  | .doctype name publicId systemId forceQuirks => by
    have same : (Web.nodeRecord (.doctype name publicId systemId forceQuirks) : Web.Bindings.Make M (Value M)) = Web.Bindings.record [(n%"doctype", .str (M.strLit name)),
        (n%"public ID", .str (M.strLit publicId)), (n%"system ID", .str (M.strLit systemId)), (n%"force-quirks flag", .bool forceQuirks)] := rfl
    rw [same]
    exact record_makes h [(_, .str _), (_, .str _), (_, .str _), (_, .bool _)]
  | .text t => by
    have same : (Web.nodeRecord (.text t) : Web.Bindings.Make M (Value M)) = Web.Bindings.record [(n%"text", .str (M.strLit t))] := rfl
    rw [same]
    exact record_makes h [(_, .str _)]
  | .element name attributes children => by
    have same : (Web.nodeRecord (.element name attributes children) : Web.Bindings.Make M (Value M)) = Web.attributeRecords attributes >>= fun as =>
        Web.nodeRecords children >>= fun cs => Web.Bindings.list as >>= fun a => Web.Bindings.list cs >>= fun c =>
          Web.Bindings.record [(n%"name", .str (M.strLit name)), (n%"attributes", a), (n%"children", c)] := rfl
    rw [same]
    exact (attributeRecords_makes h attributes).bind fun as => (nodeRecords_makes h children).bind fun cs => (list_makes h as).bind fun a => (list_makes h cs).bind fun c =>
      record_makes h [(_, .str _), (_, a), (_, c)]
theorem nodeRecords_makes (h : Fills M F R) : ∀ ns : List Web.PageNode, MakesAlike R (List.map F.val) (Web.nodeRecords ns) (Web.nodeRecords ns)
  | [] => .pure []
  | n :: ns => by
    have same : (Web.nodeRecords (n :: ns) : Web.Bindings.Make M (List (Value M))) =
        ((Web.nodeRecord n : Web.Bindings.Make M (Value M)) >>= fun v => Web.nodeRecords ns >>= fun vs => Pure.pure (v :: vs) : Web.Bindings.Make M (List (Value M))) := rfl
    rw [same]
    exact (nodeRecord_makes h n).bind fun v => (nodeRecords_makes h ns).bind fun vs => .pure (v :: vs)
end

/-- The Record of the page that is opened (`Web.thePageToOpen`). -/
def pageRecord (page : Web.PageSource) : Web.Bindings.Make M (Value M) := Web.nodeRecords page.nodes >>= fun ns => Web.Bindings.list ns >>= fun children =>
  Web.Bindings.record [(n%"URL", .str (M.strLit page.url)), (n%"children", children)]

theorem pageRecord_makes (h : Fills M F R) (page : Web.PageSource) : MakesAlike (M := M) R F.val (pageRecord page) (pageRecord page) :=
  (nodeRecords_makes h page.nodes).bind fun ns => (list_makes h ns).bind fun children => record_makes h [(_, .str _), (_, children)]

/-! ## The operations -/

/-- No unknown is a byte sequence. -/
theorem bytesOf_same {v : Value M} {bs : List Nat} (hb : Web.bytesOf v = some bs) : F.val v = v := by cases v <;> first | rfl | cases hb

theorem bytesOfParts_same : ∀ {vs : List (Value M)} {bs : List Nat}, Web.bytesOfParts vs = some bs → vs.map F.val = vs
  | [], _, _ => rfl
  | v :: vs, bs, h => by
    unfold Web.bytesOfParts at h
    split at h
    · next hb => rw [List.map_cons, bytesOfParts_same hb]; rfl
    · next hb =>
      obtain ⟨_, hv, _⟩ := Option.map_eq_some_iff.1 h
      rw [List.map_cons, bytesOf_same hv, bytesOfParts_same hb]
    · cases h

section
variable {O : Outside → Outside → Prop} {s t : Web.State M} {to : Host.Choice → Host.Choice → Prop} (hR : R σ τ) (hh : PageFilled F O s t) (k k' : Nat)
include hR hh

/-- Something new in the store, where the host keeps its state. -/
theorem new_alike {x y : Web.Bindings.Make M (Value M)} (hx : MakesAlike R F.val x y) :
    AnswersAlike to F R (PageFilled F O) (.value (x σ).1 (x σ).2 s) (.value (y τ).1 (y τ).2 t) := by
  obtain ⟨h₁, h₂⟩ := hx.made hR
  rw [h₁]
  exact .value h₂ hh

/-- A value with no unknowns and no addresses in it. -/
theorem same_alike {v : Value M} (hv : F.val v = v) : AnswersAlike to F R (PageFilled F O) (.value v σ s) (.value v τ t) := by
  have := AnswersAlike.value (F := F) (to := to) (v := v) hR hh
  rwa [hv] at this

theorem thePageToOpen_alike (h : Fills M F R) (hp : t.page = s.page) : AnswersAlike to F R (PageFilled F O) (Web.thePageToOpen k σ s) (Web.thePageToOpen k' τ t) := by
  have := new_alike (to := to) hR hh (pageRecord_makes h s.page)
  unfold Web.thePageToOpen
  rw [hp]
  exact this

theorem listOfBytes_alike (nb : F.both = false) (h : Fills M F R) (sequence : Value M) :
    AnswersAlike to F R (PageFilled F O) (Web.listOfBytes sequence k σ s) (Web.listOfBytes (F.val sequence) k' τ t) := by
  unfold Web.listOfBytes
  cases hb : Web.bytesOf sequence with
  | none => exact .stop
  | some bs =>
    rw [bytesOf_same hb, hb]
    exact new_alike hR hh (list_makes' h (by rw [List.map_map]; rfl))

theorem byteSequenceOf_alike (nb : F.both = false) (h : Fills M F R) (parts : Value M) :
    AnswersAlike to F R (PageFilled F O) (Web.byteSequenceOf parts k σ s) (Web.byteSequenceOf (F.val parts) k' τ t) := by
  cases parts with
  | list r =>
    simp only [Filling.val, Web.byteSequenceOf, h.elems r hR]
    cases hb : Web.bytesOfParts (M.elems σ r) with
    | none => exact .stop
    | some bs =>
      rw [bytesOfParts_same hb, hb]
      exact .value (v := .text _) hR hh
  | _ => exact .stop

theorem waitForAnAnswer_alike (nb : F.both = false) (method : Value M) (url : M.Str) (steps : Value M) :
    AnswersAlike to F R (PageFilled F O) (Web.waitForAnAnswer method url steps k σ s) (Web.waitForAnAnswer (F.val method) url (F.val steps) k' τ t) := by
  unfold Web.waitForAnAnswer
  cases hb : Web.bytesOf method with
  | none => exact .stop
  | some bs =>
    rw [bytesOf_same hb, hb]
    exact startSteps_alike hR hh k k' _ steps rfl

theorem domain_alike (domain : Option (List Nat)) : AnswersAlike to F R (PageFilled F O) (.value (Web.domainOrFailure domain) σ s) (.value (Web.domainOrFailure domain) τ t) :=
  same_alike hR hh (by cases domain <;> rfl)

theorem registrableDomainByTheList_alike (host : M.Str) :
    AnswersAlike to F R (PageFilled F O) (Web.registrableDomainByTheList host k σ s) (Web.registrableDomainByTheList host k' τ t) :=
  same_alike hR hh (by cases Web.Suffixes.registrableDomain (M.strUnits host) <;> rfl)

end

end Facts
