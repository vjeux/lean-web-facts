import Facts.Step

/-!
# One filling after another

If a store is another one with its unknowns filled in and its cells elsewhere, and a third one is that one with its unknowns filled in, then the third is the first with
its unknowns filled in, too (spec 020 FR2). And each store is itself, with nothing filled in.
-/

namespace Facts

open Ecma Ecma.Machine

section
variable {S : Sorts}

theorem LanguageValue.same {v w : LanguageValue S} (h : v.val = w.val) : v = w := by cases v; cases w; cases h; rfl

namespace Filling

/-! ## The filling that changes nothing -/

/-- Every cell is where it is, and nothing is unknown. -/
def same : Filling S where
  addr r := r
  addr_inj h := .inl h
  unknown _ := none
  both := true
  pure _ := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

mutual
theorem same_val : ∀ v : Val S, same.val v = v
  | .completion _ v w => by simp only [val, same_val v, same_val w]
  | .closure _ vs | .rest vs => by simp only [val, same_vals vs]
  | .prop _ k => by simp only [val, same_val k]; rfl
  | .real x => both_real _ rfl x
  | .sym _ | .obj _ | .list _ | .record _ | .node _ _ | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .math _ | .enum _ | .alg _ | .text _ | .charSet _
  | .interval _ _ _ | .absent => rfl
theorem same_vals : ∀ vs : List (Val S), same.vals vs = vs
  | [] => rfl
  | v :: vs => by simp only [vals, same_val v, same_vals vs]
end

theorem same_map (vs : List (Val S)) : vs.map same.val = vs := by rw [← vals_eq, same_vals]

theorem same_lang (v : LanguageValue S) : same.lang v = v := LanguageValue.same (same_val v.val)

theorem same_key (k : Key S) : same.key k = k := by cases k <;> rfl

theorem same_property (p : Property S) : same.property p = p := by cases p <;> simp only [property, same_lang]

theorem same_binding (b : Binding S) : same.binding b = b := by cases b <;> simp only [binding, same_lang, same_val]

theorem same_frame (f : Frame S) : same.frame f = f := by
  cases f with
  | alg => simp only [frame, locals, same_map]
  | resumed => rfl

/-! ## One after another -/

/-- From each address to where `F` has it, and from there to where `G` has that. What `F` puts in the place of an unknown can have unknowns of `G`. -/
def comp (G F : Filling S) : Filling S where
  addr r := G.addr (F.addr r)
  shared r := F.shared r || G.shared (F.addr r)
  stays r := F.stays r || G.stays (F.addr r)
  addr_inj h := by
    rcases G.addr_inj h with h | ⟨h₁, h₂⟩
    · rcases F.addr_inj h with h | ⟨h₁, h₂⟩
      · exact .inl h
      · rw [h₁, h₂]; exact .inr ⟨rfl, rfl⟩
    · rw [h₁, h₂, Bool.or_true, Bool.or_true]; exact .inr ⟨rfl, rfl⟩
  unknown r := match F.unknown r with
    | some w => some (G.lang w)
    | none => G.unknown (F.addr r)
  marks r := match F.marks r with
    | some w => some (G.thing w)
    | none => G.marks r
  unsaid r s := F.unsaid r s || G.unsaid (F.addr r) s
  secret r := F.secret r || G.secret (F.addr r)
  both := F.both && G.both
  pure h := by
    obtain ⟨hF, hG⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨fun r => by simp only [(F.pure hF).1, (G.pure hG).1], fun r => by simp only [(F.pure hF).2.1, (G.pure hG).2.1],
      fun r s => by rw [(F.pure hF).2.2.1, (G.pure hG).2.2.1]; rfl, fun r => by rw [(F.pure hF).2.2.2.1, (G.pure hG).2.2.2.1]; rfl,
      fun r => by rw [(F.pure hF).2.2.2.2.1, (G.pure hG).2.2.2.2.1]; rfl, fun r => by rw [(F.pure hF).2.2.2.2.2, (G.pure hG).2.2.2.2.2]; rfl⟩

variable (G F : Filling S)

theorem comp_fixed (r : Ref) : (G.comp F).fixed r = (F.fixed r || G.fixed (F.addr r)) := by
  show ((F.shared r || G.shared (F.addr r)) || (F.stays r || G.stays (F.addr r))) = ((F.shared r || F.stays r) || (G.shared (F.addr r) || G.stays (F.addr r)))
  cases F.shared r <;> cases F.stays r <;> cases G.shared (F.addr r) <;> rfl

theorem comp_sym (r : Ref) : (G.comp F).val (.sym r) = G.val (F.val (.sym r)) := by
  cases h : F.unknown r with
  | some w =>
    rw [F.val_sym_unknown h, (G.comp F).val_sym_unknown (w := G.lang w) (by simp only [comp, h])]; rfl
  | none =>
    rw [F.val_sym h]
    have hc : (G.comp F).unknown r = G.unknown (F.addr r) := by simp only [comp, h]
    cases hg : G.unknown (F.addr r) with
    | some w => rw [G.val_sym_unknown hg, (G.comp F).val_sym_unknown (hc.trans hg)]
    | none => rw [G.val_sym hg, (G.comp F).val_sym (hc.trans hg)]; rfl

theorem comp_real (x : RealTerm) : (G.comp F).val (.real x) = G.val (F.val (.real x)) := by
  have hc : (G.comp F).behind x = match F.behind x with | some w => some (G.thing w) | none => G.behind x := by
    simp only [behind]
    cases marked x <;> rfl
  cases h : F.behind x with
  | some w => rw [F.val_real_unknown h, (G.comp F).val_real_unknown (w := G.thing w) (by rw [hc, h])]; rfl
  | none =>
    rw [h] at hc
    rw [F.val_real h]
    cases hg : G.behind x with
    | some m => rw [G.val_real_unknown hg, (G.comp F).val_real_unknown (hc.trans hg)]
    | none => rw [G.val_real hg, (G.comp F).val_real (hc.trans hg)]

mutual
theorem comp_val : ∀ v : Val S, (G.comp F).val v = G.val (F.val v)
  | .sym r => comp_sym G F r
  | .completion t v w => by simp only [val, comp_val v, comp_val w]
  | .closure a vs => by simp only [val, comp_vals vs]
  | .prop o k => by simp only [val, comp_val k]; rfl
  | .rest vs => by simp only [val, comp_vals vs]
  | .real x => comp_real G F x
  | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .obj _ | .math _ | .enum _ | .list _ | .record _ | .alg _ | .node _ _ | .text _
  | .charSet _ | .interval _ _ _ | .absent => rfl
theorem comp_vals : ∀ vs : List (Val S), (G.comp F).vals vs = G.vals (F.vals vs)
  | [] => rfl
  | v :: vs => by simp only [vals, comp_val v, comp_vals vs]
end

theorem comp_map (vs : List (Val S)) : vs.map (G.comp F).val = (vs.map F.val).map G.val := by
  rw [List.map_map]; exact List.map_congr_left fun v _ => comp_val G F v

theorem comp_lang (v : LanguageValue S) : (G.comp F).lang v = G.lang (F.lang v) := LanguageValue.same (comp_val G F v.val)

theorem comp_property (p : Property S) : (G.comp F).property p = G.property (F.property p) := by cases p <;> simp only [property, comp_lang]

theorem comp_binding (b : Binding S) : (G.comp F).binding b = G.binding (F.binding b) := by cases b <;> simp only [binding, comp_lang, comp_val]

theorem comp_key (k : Key S) : (G.comp F).key k = G.key (F.key k) := by cases k <;> rfl

theorem comp_frame (f : Frame S) : (G.comp F).frame f = G.frame (F.frame f) := by
  cases f with
  | alg id pc L d => simp only [frame, locals, comp_map]
  | resumed c d => rfl

theorem comp_fields (fs : List (Name × Val S)) : (G.comp F).fields fs = G.fields (F.fields fs) := by
  unfold fields
  rw [List.map_map]
  exact List.map_congr_left fun p _ => by simp only [comp_val, Function.comp]

end Filling

end

namespace Exact

open EcmaEngine

variable {F G : Filling sorts} {σ τ υ : Store}

/-- What is under none of the names of two kinds. -/
theorem others_or {κ α : Type} (p q : κ → Bool) (ps : List (κ × α)) : others (fun k => p k || q k) ps = others q (others p ps) := by
  unfold others
  rw [List.filter_filter]
  exact List.filter_congr fun _ _ => by rw [Bool.not_or, Bool.and_comm]

theorem others_comm {κ α : Type} (p q : κ → Bool) (ps : List (κ × α)) : others p (others q ps) = others q (others p ps) := by
  rw [← others_or, ← others_or]; exact congrArg (others · ps) (funext fun k => Bool.or_comm _ _)

/-- Of what two fillings say one after the other, both have to say something. -/
theorem others_filled {κ α β γ : Type} {p q : κ → Bool} {g g' : κ → κ} {f : α → β} {f' : β → γ} (hg : ∀ k, q (g k) = q k) (hg' : ∀ k, p (g' k) = p k) {xs : List (κ × α)}
    {ys : List (κ × β)} {zs : List (κ × γ)} (h : others p ys = (others p xs).map fun x => (g x.1, f x.2)) (h' : others q zs = (others q ys).map fun y => (g' y.1, f' y.2)) :
    others (fun k => p k || q k) zs = (others (fun k => p k || q k) xs).map fun x => (g' (g x.1), f' (f x.2)) := by
  rw [others_or, others_comm, h', others_map hg', others_comm, h, others_map hg, others_or, List.map_map]; rfl

/-- A key that is alone in both is alone in the two together. Of a name nothing has to be known, since no name is a Symbol. -/
theorem keys_comp {r : Ref} {c d : Cell} (h : CellFilled F r c d) (hd : ∀ p ∈ d.props.toList, G.sharesKey p.1 = false) : ∀ p ∈ c.props.toList, (G.comp F).sharesKey p.1 = false := by
  intro p hp
  cases hk : p.1 with
  | str => rfl
  | sym s =>
    have h₁ := h.keys p hp
    rw [hk] at h₁
    obtain ⟨b, hb⟩ := lookup_of_mem (show (Key.sym s, p.2) ∈ c.props.toList by rw [← hk]; exact hp)
    have there := h.props.found (.sym s) rfl
    rw [hb] at there
    have h₂ := hd _ (lookup_mem there)
    show (F.shared s || G.shared (F.addr s)) = false
    rw [show F.shared s = false from h₁, show G.shared (F.addr s) = false from h₂]; rfl

theorem CellFilled.comp {r : Ref} {c d e : Cell} (h : CellFilled F r c d) (h' : CellFilled G (F.addr r) d e) : CellFilled (G.comp F) r c e where
  keys := keys_comp h h'.keys
  kind := h'.kind.trans h.kind
  fields := by
    have both : (G.comp F).hidden r = fun f => F.hidden r f || G.hidden (F.addr r) f := funext fun f => by
      show ((F.secret r || G.secret (F.addr r)) && isSecret f) = ((F.secret r && isSecret f) || (G.secret (F.addr r) && isSecret f))
      cases F.secret r <;> cases G.secret (F.addr r) <;> cases isSecret f <;> rfl
    rw [both, others_filled (g := id) (g' := id) (fun _ => rfl) (fun _ => rfl) h.fields h'.fields]
    exact List.map_congr_left fun p _ => by simp only [id, Filling.comp_val]
  elems := by rw [h'.elems, h.elems, Filling.comp_map]
  props := h.props.comp h'.props (Filling.comp_key G F) (Filling.comp_property G F) fun _ => rfl
  bindings := by
    rw [show (G.comp F).unsaid r = fun k => F.unsaid r k || G.unsaid (F.addr r) k from rfl, others_filled (g := id) (g' := id) (fun _ => rfl) (fun _ => rfl) h.bindings h'.bindings]
    exact List.map_congr_left fun p _ => by simp only [id, Filling.comp_binding]
  suspended := by
    rw [h'.suspended, h.suspended, List.map_map]
    exact List.map_congr_left fun f _ => by simp only [Function.comp, Filling.comp_frame]

theorem Filled.comp (h : Filled F σ τ) (h' : Filled G τ υ) : Filled (G.comp F) σ υ where
  next k := by show G.addr (F.addr (σ.size + k)) = _; rw [h.next, h'.next]
  alone k := by rw [Filling.comp_fixed, h.alone, h.next, h'.alone]; rfl
  cells r := by
    have h₁ := h.cells r
    have h₂ := h'.cells (F.addr r)
    show AtFilled (G.comp F) r (σ.cell? r) (υ.cell? (G.addr (F.addr r)))
    revert h₁ h₂
    generalize σ.cell? r = c, τ.cell? (F.addr r) = d, υ.cell? (G.addr (F.addr r)) = e
    intro h₁ h₂
    cases h₁ with
    | none => cases h₂; exact .none
    | some h₁ => cases h₂ with
      | some h₂ => exact .some (h₁.comp h₂)

end Exact

/-- The same of configurations. The hosts have to agree on what comes of their relations. -/
theorem Under.comp {M : Model} {H H' H'' : HostOps M} {F G : Filling M.toSorts} {R R' R'' : M.Store → M.Store → Prop} {HR : Nat → Nat → H.State → H'.State → Prop}
    {HR' : Nat → Nat → H'.State → H''.State → Prop} {HR'' : Nat → Nat → H.State → H''.State → Prop} {c : Config M H} {d : Config M H'} {e : Config M H''}
    (h : Under F R HR c d) (h' : Under G R' HR' d e) (hR : R c.store d.store → R' d.store e.store → R'' c.store e.store)
    (hH : HR c.steps d.steps c.host d.host → HR' d.steps e.steps d.host e.host → HR'' c.steps e.steps c.host e.host) : Under (G.comp F) R'' HR'' c e where
  frames := by rw [h'.frames, h.frames, List.map_map]; exact List.map_congr_left fun f _ => (Filling.comp_frame G F f).symm
  context := by rw [h'.context, h.context, List.map_map]; rfl
  agent := by rw [h'.agent, h.agent]; rfl
  store := hR h.store h'.store
  host := hH h.host h'.host

end Facts
