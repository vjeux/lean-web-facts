import Facts.Web.Texts

/-!
# What a page logs, with unknowns

A request and an error that nothing caught go into the ledger as text, with the number of the step they come from. A text that depends on an unknown is refused here. The
numbers of the steps differ between two runs, so each of these theorems is about what the two ledgers have to do with each other after the entry (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-- The same outside with one more effect. -/
def Outside.logged (o : Outside) (step : Nat) (effect : Host.Effect) (cause : Host.CauseId) : Outside := { o with effects := ⟨effect, cause, step⟩ :: o.effects }

/-- The same with one more error. -/
def Outside.reported (o : Outside) (step : Nat) (kind : Host.ErrorKind) (name message : String) (cause : Host.CauseId) : Outside :=
  { o with errors := ⟨kind, name, message, cause, step⟩ :: o.errors }

/-! ## What is read of something that was thrown -/

/-- Whether the value of a property is no unknown, wherever it stands in the prototype chain, and it is known of each object on the way if it has the property, and of each [[Prototype]]
what kind of value it is (`Web.read`). -/
def Knowledge.knowsRead (K : Knowledge M.toSorts) (σ : M.Store) (key : Utf16) : (fuel : Nat) → Ref → Bool
  | 0, _ => true
  | fuel + 1, o => K.saysOf o (M.strLit key) && match M.prop σ o (.str (M.strLit key)) with
    | some (.data v _ _ _) => (K.of v.val).isNone
    | some (.accessor ..) => true
    | none => match M.field σ o n%"Prototype" with
      | .obj p => K.knowsRead σ key fuel p
      | v => K.hasKind v

/-- Whether nothing that a report says of a thrown object is an unknown (`Web.describeThrown`). -/
def Knowledge.knowsThrown (K : Knowledge M.toSorts) (σ : M.Store) (o : Ref) : Bool :=
  (K.of (M.field σ o n%"name")).isNone && (K.of (M.field σ o n%"message")).isNone && K.knowsRead σ u%"name" 1000 o && K.knowsRead σ u%"message" 1000 o

/-- What `Web.read` makes of what it reads of one object. -/
def readAt (more : Ref → Web.Read M) (p : Option (Property M.toSorts)) (proxy prototype : Value M) : Web.Read M := match p, proxy, prototype with
  | some (.data ⟨.str s, _⟩ _ _ _), .absent, _ => .string s
  | none, .absent, .obj p => more p
  | none, .absent, .null => .absent
  | _, _, _ => .unknown

/-- Nothing can be said of a Proxy. -/
theorem readAt_proxy {more : Ref → Web.Read M} {p : Option (Property M.toSorts)} {proxy prototype : Value M} (hp : proxy ≠ .absent) : readAt more p proxy prototype = .unknown := by
  unfold readAt
  split <;> first
    | exact absurd rfl hp
    | rfl

theorem read_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (key : Utf16) : ∀ (fuel : Nat) (o : Ref), K.knowsRead σ key fuel o = true →
    Web.read τ key fuel (F.addr o) = Web.read σ key fuel o
  | 0, _, _ => rfl
  | fuel + 1, o, hk => by
    have ih := read_eq h hF hR key fuel
    unfold Knowledge.knowsRead at hk
    obtain ⟨says, hk⟩ := Bool.and_eq_true_iff.1 hk
    have hp : M.prop τ (F.addr o) (.str (M.strLit key)) = (M.prop σ o (.str (M.strLit key))).map F.property := h.prop o (.str (M.strLit key)) hR (hF.saysOf says)
    show readAt (Web.read τ key fuel) _ _ _ = readAt (Web.read σ key fuel) _ _ _
    rw [hp, h.plain o _ hR, h.plain o _ hR]
    by_cases ha : M.field σ o n%"ProxyTarget" = .absent
    · rw [ha]
      cases hv : M.prop σ o (.str (M.strLit key)) with
      | none =>
        rw [hv] at hk
        revert hk
        generalize M.field σ o n%"Prototype" = v
        intro hk
        cases v with
        | obj p => exact ih p hk
        | sym r => rcases hF.cases hk with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
        | real x => by_real (hF.hides (not_hidden hk))
        | _ => rfl
      | some p =>
        rw [hv] at hk
        cases p with
        | accessor => rfl
        | data v w e c =>
          obtain ⟨v, hl⟩ := v
          cases v with
          | sym r =>
            show readAt _ (some (.data (F.lang ⟨.sym r, hl⟩) w e c)) _ _ = _
            have he : F.lang ⟨.sym r, hl⟩ = ⟨.sym (F.addr r), rfl⟩ := LanguageValue.same (hF.sym (Option.isNone_iff_eq_none.1 hk))
            rw [he]; rfl
          | real => cases hl
          | _ => rfl
    · rw [readAt_proxy ha, readAt_proxy fun e => ha ((F.val_absent_iff _).1 e)]

/-- The String that a value is. -/
def string? : Value M → Option M.Str
  | .str s => some s
  | _ => none

theorem string?_eq (hF : F.Knows K) {v : Value M} (hv : (K.of v).isNone = true) : string? (F.val v) = string? v := by
  cases v <;> first
    | rfl
    | (rw [hF.sym (Option.isNone_iff_eq_none.1 hv)]; rfl)
    | (rw [hF.real_none (Option.isNone_iff_eq_none.1 hv)])

theorem string?_some {v : Value M} {s : M.Str} (h : string? v = some s) : v = .str s := by cases v <;> cases h; rfl

/-- What a report says of an object whose slots have these values, where `known` is for one without a String in them (`Web.describeThrown`). -/
def describedBy (known : String × String) (data name message : Value M) : String × String := match data, name, message with
  | .absent, _, _ => ("", "an object")
  | _, .str name, .str message => (Web.text name, Web.text message)
  | _, _, _ => known

theorem describedBy_there (known : String × String) {data : Value M} (hd : data ≠ .absent) (name message : Value M) : describedBy known data name message =
    match string? name, string? message with
    | some name, some message => (Web.text name, Web.text message)
    | _, _ => known := by
  unfold describedBy
  split
  · exact absurd rfl hd
  · rfl
  · next h =>
    split
    · next hn hm => exact absurd (string?_some hm) (h _ _ (string?_some hn))
    · rfl

theorem describedBy_eq (hF : F.Knows K) (known : String × String) (data : Value M) {name message : Value M} (hn : (K.of name).isNone = true) (hm : (K.of message).isNone = true) :
    describedBy known (F.val data) (F.val name) (F.val message) = describedBy known data name message := by
  by_cases hd : data = .absent
  · rw [hd]; rfl
  · rw [describedBy_there known hd, describedBy_there known fun e => hd ((F.val_absent_iff _).1 e), string?_eq hF hn, string?_eq hF hm]

theorem describeThrown_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {o : Ref} (hk : K.knowsThrown σ o = true) :
    Web.describeThrown τ (F.addr o) = Web.describeThrown σ o := by
  simp only [Knowledge.knowsThrown, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hk
  unfold Web.describeThrown
  rw [read_eq h hF hR _ _ _ h₃, read_eq h hF hR _ _ _ h₄, h.plain o _ hR, h.plain o _ hR, h.plain o _ hR]
  exact describedBy_eq hF _ _ h₁ h₂

/-! ## The operations -/

/-- `LogAnError` when some values are not known: it must be known whether an object was thrown, and one is reported when nothing that the report says of it is an unknown. -/
def Knowledge.logAnError (K : Knowledge M.toSorts) (kind : Name) (thrown : Value M) (string : M.Str) : Host.Op M (Web.State M) := fun step σ s =>
  match (match thrown with | .obj o => K.knowsThrown σ o | v => K.hasKind v) with
  | true => Web.logAnError kind thrown string step σ s
  | false => .stop (.unsupported n%"#unknown")

section
variable {O O' : Outside → Outside → Prop} {s t : Web.State M} {to : Host.Choice → Host.Choice → Prop} (hR : R σ τ) (hh : PageFilled F O s t) (k k' : Nat)
include hR hh

/-- `O` is what was said of the two sides before the entry, and `O'` after it. -/
theorem logARequest_alike (nb : F.both = false) (hO : ∀ e c, O' ((outside s).logged k e c) ((outside t).logged k' e c)) (destination initiator : M.Str) (method : Value M) (url : M.Str) :
    AnswersAlike to F R (PageFilled F O') (Web.logARequest destination initiator method url k σ s) (Web.logARequest destination initiator (F.val method) url k' τ t) := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  unfold Web.logARequest
  cases hb : Web.bytesOf method with
  | none => exact .stop
  | some bytes =>
    rw [bytesOf_same hb, hb]
    exact .value (v := .enum _) hR { hh with outside := hO _ s.ledger.current }

theorem logAnError_alike (nb : F.both = false) (h : Fills M F R) (hF : F.Knows K)
    (hO : ∀ kind name message c, O' ((outside s).reported k kind name message c) ((outside t).reported k' kind name message c)) (kind : Name) (thrown : Value M) (string : M.Str) :
    AnswersAlike to F R (PageFilled F O') (K.logAnError kind thrown string k σ s) (Web.logAnError kind (F.val thrown) string k' τ t) := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  unfold Knowledge.logAnError
  split
  · next hk =>
    have hv : ∃ name message, ∀ (kind : Host.ErrorKind), Web.reported σ s.ledger k kind string thrown = s.ledger.report k kind name message ∧
        Web.reported τ (F.page s o).ledger k' kind string (F.val thrown) = (F.page s o).ledger.report k' kind name message := by
      cases thrown with
      | obj o' =>
        refine ⟨(Web.describeThrown σ o').1, (Web.describeThrown σ o').2, fun kind => ⟨rfl, ?_⟩⟩
        show (F.page s o).ledger.report k' kind (Web.describeThrown τ (F.addr o')).1 (Web.describeThrown τ (F.addr o')).2 = _
        rw [describeThrown_eq h hF hR hk]
      | sym r =>
        refine ⟨"", Web.text string, fun kind => ⟨rfl, ?_⟩⟩
        rcases hF.cases hk with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
      | real x =>
        refine ⟨"", Web.text string, fun kind => ⟨rfl, ?_⟩⟩
        by_real (hF.hides (not_hidden hk))
      | _ => exact ⟨"", Web.text string, fun kind => ⟨rfl, rfl⟩⟩
    obtain ⟨name, message, hv⟩ := hv
    unfold Web.logAnError
    split
    · rw [(hv .exception).1, (hv .exception).2]
      exact .value (v := .enum _) hR { hh with outside := hO .exception name message s.ledger.current }
    · rw [(hv .rejection).1, (hv .rejection).2]
      exact .value (v := .enum _) hR { hh with outside := hO .rejection name message s.ledger.current }
    · exact .stop
  · exact .stop

end

end Facts
