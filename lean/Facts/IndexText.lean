import Ecma.Meta.Decide
import Ecma.Terms
import EcmaEngine.KeyCorrect
import EcmaParse.Es2026.AnnexB.Parser
import EcmaParse.Es2026.Parser

/-!
# The parser reads the text of an index as that number

Where an Array gets an element, the standard asks ToUint32 (§7.1.7) which index the name is, and that parses the name as a |StringNumericLiteral| (§7.1.4.1). Here is what the parser that
pages have makes of the text of every array index: a tree from which the rules of the standard find just this number (`reads_index`).

An index has ten digits at most. After each digit the parser is in a state of the same form, whatever the digits before it were: only the tree of these is another one. So the kernel runs the
parser over one digit, once for each place and each digit, with any tree for what is before it.
-/

namespace Facts.IndexText

open Ecma Ecma.Machine EcmaParse

/-- The lexer of the texts that aren't source text, as pages have it. -/
abbrev lexer : Lexer := EcmaParse.Es2026.AnnexB.texts

/-- The code point that the digit `d` at the place `i` is. -/
def charAt (i d : Nat) : Ch := ⟨i, i + 1, 48 + d, []⟩

/-- The tree of a digit. -/
def digit (i d : Nat) : Raw := .node (((decimalDigits[d]?).map (·.1)).getD 0) 0 [.leaf i (i + 1) (48 + d)]

/-- The tree of one digit, and that of some digits and one more. -/
def one (d : Nat) : Raw := .node n%"DecimalDigits.1" 0 [digit 0 d]
def more (t : Raw) (i d : Nat) : Raw := .node n%"DecimalDigits.2" 0 [t, digit i d]

/-- The trees around that of the digits. -/
def unsigned (t : Raw) : Raw := .node n%"StrUnsignedDecimalLiteral.4" 0 [t, .absent]
def decimal (t : Raw) : Raw := .node n%"StrDecimalLiteral.1" 0 [unsigned t]
def numeric (t : Raw) : Raw := .node n%"StrNumericLiteral.1" 0 [decimal t]
def whole (t : Raw) : Raw := .node n%"StringNumericLiteral.2" 0 [.absent, numeric t, .absent]

/-! ## The states of the parser -/

/-- An item that began at the start of the text. -/
def item (alt nt : Nat) (rest : List Sym) (kids : List Raw) : Thread := { alt, args := 0, rest, kids := kids.map .raw, frames := [], org := 0, nt }

/-- Where the text begins. -/
def first : Col := { mask := 4435460063677573, wait := [item n%"StringNumericLiteral.2" 0 [.n 15, .e .absent] [.absent], item n%"StringNumericLiteral.2" 0 [.n 15, .n 14] [.absent]] }

/-- After some digits, whose tree is `t`. -/
def later (t : Raw) : Col where
  mask := 34502364288
  wait := [item n%"StringNumericLiteral.2" 0 [.n 14] [numeric t, .absent], item n%"StrUnsignedDecimalLiteral.4" 17 [.n 27] [t], item n%"DecimalDigits.2" 26 [.n 7] [t]]

/-- The places before the last one. `ts` are the trees of the digits up to each, the last one first. -/
def places : List Raw → Tab Col
  | [] => .nil
  | [_] => (Tab.nil).set 0 first
  | _ :: t :: ts => (places (t :: ts)).set (ts.length + 1) (later t)

/-- What the parser knows after some digits, whose tree is `t`. The last one is `d`, at the place `i`. -/
def after (i d : Nat) (t : Raw) (seen : Seen) : Cur where
  mask := 34502364288
  wait := [item n%"StringNumericLiteral.2" 0 [.n 14] [numeric t, .absent], item n%"StrUnsignedDecimalLiteral.4" 17 [.n 27] [t], item n%"DecimalDigits.2" 26 [.n 7] [t]]
  scan := [item n%"StrUnsignedDecimalLiteral.2" 17 [.t 68, .e .absent, .e .absent] [t], item n%"StrUnsignedDecimalLiteral.2" 17 [.t 68, .e .absent, .n 27] [t],
    item n%"StrUnsignedDecimalLiteral.2" 17 [.t 68, .n 26, .e .absent] [t], item n%"StrUnsignedDecimalLiteral.2" 17 [.t 68, .n 26, .n 27] [t]]
  done := [⟨0, 0, .raw (whole t)⟩, ⟨0, 15, .raw (numeric t)⟩, ⟨0, 2, .raw (decimal t)⟩, ⟨0, 17, .raw (unsigned t)⟩, ⟨0, 26, .raw t⟩, ⟨i, 7, .raw (digit i d)⟩]
  seen

/-- What it knows at the beginning, and then after each digit. -/
def known (d : Nat) : List Raw → Cur
  | [] => { first with scan := [], done := [], seen := [] }
  | [t] => after 0 d t [(0, 67272837)]
  | t :: _ :: ts => after (ts.length + 1) d t [(ts.length + 1, 128), (0, 67272709)]

/-- The state after the digits with these trees. The last digit is `d`. -/
def state (d : Nat) (ts : List Raw) : St where
  i := ts.length
  cols := places ts
  load := match ts with
    | [] => 0
    | _ :: ts => 11 + 12 * ts.length
  cur := known d ts
  next := 1024

theorem starts (zw : Nat → List Kid → Bool) : St.init lexer.C [0] zw = .ok (state 0 []) := by kernel_computes

/-- One step of the engine, from its parts: which items go past the digit, and what follows from them. -/
theorem feeds {C : CG} {s : St} {k : Tok} {zw : Nat → List Kid → Bool} {θ : Thread} {θs : List Thread} {cols : Tab Col} {n : Nat} {cur : Cur} (shifts : Engine.shift C s.i s.cur k.terms = θ :: θs)
    (fits : Tab.fits s.i = true) (at_ : s.cols.set s.i s.cur.toCol = cols) (fuel : Engine.fuel C (s.load + (s.cur.wait.length + C.most)) (θ :: θs).length = n)
    (closes : Engine.close C cols zw (s.i + 1) n (θ :: θs) (.start 0) = .ok cur) (early : Nat.blt (s.i + 1) s.next = true) :
    St.feed C s k zw = some (.ok { i := s.i + 1, cols, load := s.load + (s.cur.wait.length + C.most), cur, next := s.next }) := by
  unfold St.feed
  rw [shifts]
  simp only
  rw [ite_eq_left fits, at_, fuel, closes]
  simp only
  unfold St.tidy
  rw [early]

/-- The item of a digit that has been read. -/
def read (i d : Nat) : Thread := { alt := ((decimalDigits[d]?).map (·.1)).getD 0, args := 0, rest := [], kids := [.raw (.leaf i (i + 1) (48 + d))], frames := [], org := i, nt := 7 }

/-- What one more digit does, whatever the digits before it were: with any tree for them, and whatever the last one was. -/
def steps (ts : List Raw) (e d : Nat) (r : Raw) : Prop :=
  ∀ zw : Nat → List Kid → Bool, St.feed lexer.C (state e ts) (lexer.tok (charAt ts.length d)) zw = some (.ok (state d (r :: ts)))

theorem each {P : Nat → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) (h₃ : P 3) (h₄ : P 4) (h₅ : P 5) (h₆ : P 6) (h₇ : P 7) (h₈ : P 8) (h₉ : P 9) : ∀ d, d < 10 → P d
  | 0, _ => h₀ | 1, _ => h₁ | 2, _ => h₂ | 3, _ => h₃ | 4, _ => h₄ | 5, _ => h₅ | 6, _ => h₆ | 7, _ => h₇ | 8, _ => h₈ | 9, _ => h₉
  | d + 10, h => absurd h (by omega)

theorem shifts : ∀ (ts : List Raw) (e : Nat), 0 < ts.length → ts.length < 10 → ∀ d, d < 10 →
    Engine.shift lexer.C ts.length (known e ts) (lexer.tok (charAt ts.length d)).terms = [read ts.length d]
  | [], _, h, _ => absurd h (by decide)
  | [t1], _, _, _ => each (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes)
    (by kernel_computes) (by kernel_computes)
  | [t2, t1], _, _, _ => each (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes)
    (by kernel_computes) (by kernel_computes)
  | [t3, t2, t1], _, _, _ => each (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes)
    (by kernel_computes) (by kernel_computes)
  | [t4, t3, t2, t1], _, _, _ => each (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes)
    (by kernel_computes) (by kernel_computes)
  | [t5, t4, t3, t2, t1], _, _, _ => each (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes)
    (by kernel_computes) (by kernel_computes)
  | [t6, t5, t4, t3, t2, t1], _, _, _ => each (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes)
    (by kernel_computes) (by kernel_computes)
  | [t7, t6, t5, t4, t3, t2, t1], _, _, _ => each (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes)
    (by kernel_computes) (by kernel_computes)
  | [t8, t7, t6, t5, t4, t3, t2, t1], _, _, _ => each (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes)
    (by kernel_computes) (by kernel_computes)
  | [t9, t8, t7, t6, t5, t4, t3, t2, t1], _, _, _ => each (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes) (by kernel_computes)
    (by kernel_computes) (by kernel_computes)
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: ts, _, _, h => absurd h (by simp only [List.length_cons]; omega)

/-- A number, computed. The kernel computes a number at once where it decides a case, and not where it compares it with another one and a variable is around. -/
def computed : Nat → Nat
  | 0 => 0
  | n + 1 => n + 1

theorem computed_eq : ∀ n, computed n = n
  | 0 | _ + 1 => rfl

/-- What the engine gives, with its numbers computed. -/
def settled : Res Cur → Res Cur
  | .ok c => .ok { mask := computed c.mask, wait := c.wait, scan := c.scan, done := c.done, seen := c.seen.map fun p => (computed p.1, computed p.2) }
  | .ambiguous => .ambiguous
  | .limit => .limit

theorem settled_eq : ∀ r, settled r = r
  | .ok c => by
    have same : (fun p : Nat × Nat => (computed p.1, computed p.2)) = id := funext fun p => by rw [computed_eq, computed_eq]; rfl
    show EcmaParse.Res.ok (Cur.mk ⟨computed c.mask, c.wait⟩ c.scan c.done (c.seen.map fun p => (computed p.1, computed p.2))) = _
    rw [computed_eq, same, List.map_id]
  | .ambiguous | .limit => rfl

theorem closes (zw : Nat → List Kid → Bool) : ∀ (ts : List Raw) (r : Raw), 0 < ts.length → ts.length < 10 → ∀ d, d < 10 → r = more (ts.headD .absent) ts.length d →
    settled (Engine.close lexer.C (places (r :: ts)) zw (ts.length + 1) (Engine.fuel lexer.C (11 + 12 * ts.length) 1) [read ts.length d] (.start 0)) = .ok (known d (r :: ts))
  | [], _, h, _ => absurd h (by decide)
  | [t1], _, _, _ => each (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes)
  | [t2, t1], _, _, _ => each (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes)
  | [t3, t2, t1], _, _, _ => each (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes)
  | [t4, t3, t2, t1], _, _, _ => each (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes)
  | [t5, t4, t3, t2, t1], _, _, _ => each (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes)
  | [t6, t5, t4, t3, t2, t1], _, _, _ => each (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes)
  | [t7, t6, t5, t4, t3, t2, t1], _, _, _ => each (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes)
  | [t8, t7, t6, t5, t4, t3, t2, t1], _, _, _ => each (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes)
  | [t9, t8, t7, t6, t5, t4, t3, t2, t1], _, _, _ => each (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes) (fun e => by subst e; kernel_computes)
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: ts, _, _, h => absurd h (by simp only [List.length_cons]; omega)

/-! ## Reading a text -/

theorem few_most : lexer.C.most = 9 := by kernel_computes

/-- The first digit. A zero isn't among them: what begins with one can be a number with another base. -/
theorem goes_first (d : Nat) (h : d < 9) : ∀ zw : Nat → List Kid → Bool, St.feed lexer.C (state 0 []) (lexer.tok (charAt 0 (d + 1))) zw = some (.ok (state (d + 1) [one (d + 1)])) :=
  each (P := fun d => d < 9 → ∀ zw : Nat → List Kid → Bool, St.feed lexer.C (state 0 []) (lexer.tok (charAt 0 (d + 1))) zw = some (.ok (state (d + 1) [one (d + 1)])))
    (fun _ zw => by kernel_computes) (fun _ zw => by kernel_computes) (fun _ zw => by kernel_computes) (fun _ zw => by kernel_computes) (fun _ zw => by kernel_computes) (fun _ zw => by kernel_computes) (fun _ zw => by kernel_computes) (fun _ zw => by kernel_computes) (fun _ zw => by kernel_computes) (fun h => absurd h (by decide)) d (by omega) h

/-- One more digit, whatever the digits before it were. -/
theorem goes {t : Raw} {ts : List Raw} {e d : Nat} (few : ts.length < 9) (hd : d < 10) (zw : Nat → List Kid → Bool) :
    St.feed lexer.C (state e (t :: ts)) (lexer.tok (charAt (ts.length + 1) d)) zw = some (.ok (state d (more t (ts.length + 1) d :: t :: ts))) := by
  have shifted := shifts (t :: ts) e (Nat.succ_pos _) (by rw [List.length_cons]; omega) d hd
  have closed := closes zw (t :: ts) (more t (ts.length + 1) d) (Nat.succ_pos _) (by rw [List.length_cons]; omega) d hd rfl
  rw [settled_eq] at closed
  have same : (state e (t :: ts)).cur.toCol = later t := by cases ts <;> rfl
  have waits : (state e (t :: ts)).cur.wait.length = 3 := by cases ts <;> rfl
  have load : (state e (t :: ts)).load + ((state e (t :: ts)).cur.wait.length + lexer.C.most) = 11 + 12 * (t :: ts).length := by
    rw [waits, few_most]; show 11 + 12 * ts.length + (3 + 9) = 11 + 12 * (ts.length + 1); omega
  have given := feeds (C := lexer.C) (s := state e (t :: ts)) (k := lexer.tok (charAt (ts.length + 1) d)) (zw := zw) (θ := read (ts.length + 1) d) (θs := [])
    (cols := places (more t (ts.length + 1) d :: t :: ts)) (n := Engine.fuel lexer.C (11 + 12 * (t :: ts).length) 1) (cur := known d (more t (ts.length + 1) d :: t :: ts)) shifted
    (by show Tab.fits (ts.length + 1) = true; unfold Tab.fits; rw [Nat.blt_eq]; have : 11 < 2 ^ Tab.depth := by decide
        omega)
    (by rw [same]; rfl) (by rw [load]; rfl) closed (by show Nat.blt (ts.length + 1 + 1) 1024 = true; rw [Nat.blt_eq]; omega)
  rw [load] at given; exact given

/-- The trees after more digits, each with the one of all before it. -/
def trees : List Nat → Raw → List Raw → Raw × List Raw
  | [], t, ts => (t, ts)
  | d :: ds, t, ts => trees ds (more t (ts.length + 1) d) (t :: ts)

theorem decode_digit {i d : Nat} (h : d < 10) (us : List Nat) : decode i ((48 + d) :: us) = charAt i d :: decode (i + 1) us := by
  have no : isLeading (48 + d) = false := by
    unfold isLeading
    rw [Bool.and_eq_false_iff]
    exact .inl (Bool.eq_false_iff.2 fun h' => by rw [Nat.ble_eq] at h'; omega)
  cases us with
  | nil => rfl
  | cons v us =>
    conv => lhs; unfold decode
    rw [no]
    rfl

theorem reads_on : ∀ (ds : List Nat) (t : Raw) (ts : List Raw) (e : Nat), (∀ d ∈ ds, d < 10) → ts.length + ds.length < 10 →
    ∃ d, lexer.readOn ds.length (decode (ts.length + 1) (ds.map (48 + ·))) (state e (t :: ts)) = .ok (some (state d ((trees ds t ts).1 :: (trees ds t ts).2)))
  | [], t, ts, e, _, _ => ⟨e, rfl⟩
  | d :: ds, t, ts, e, all, few => by
    rw [List.length_cons] at few
    have hd := all d List.mem_cons_self
    obtain ⟨d', h⟩ := reads_on ds (more t (ts.length + 1) d) (t :: ts) d (fun x hx => all x (List.mem_cons_of_mem _ hx)) (by rw [List.length_cons]; omega)
    refine ⟨d', ?_⟩
    rw [List.map_cons, decode_digit hd, List.length_cons]
    unfold Lexer.readOn
    rw [goes (by omega) hd]
    exact h

/-- The parser finds the tree of these digits in their text. -/
theorem finds {d : Nat} {ds : List Nat} (h : d < 9) (all : ∀ x ∈ ds, x < 10) (few : ds.length < 10) :
    lexer.whole n%"StringNumericLiteral" 0 (decode 0 (((d + 1) :: ds).map (48 + ·))) = some (.ok (some (whole (trees ds (one (d + 1)) []).1))) := by
  obtain ⟨e, on⟩ := reads_on ds (one (d + 1)) [] (d + 1) all (by rw [List.length_nil]; omega)
  have goal : lexer.X.instId n%"StringNumericLiteral" 0 = some 0 := by kernel_computes
  have long : (decode 1 (ds.map (48 + ·))).length = ds.length := by
    have : ∀ (ds : List Nat) (i : Nat), (∀ x ∈ ds, x < 10) → (decode i (ds.map (48 + ·))).length = ds.length := by
      intro ds
      induction ds with
      | nil => intro i _; rfl
      | cons x ds ih => intro i all; rw [List.map_cons, decode_digit (all x List.mem_cons_self), List.length_cons, ih _ fun y hy => all y (List.mem_cons_of_mem _ hy)]; rfl
    exact this ds 1 all
  have read_ : lexer.exactly [0] (decode 0 (((d + 1) :: ds).map (48 + ·))) (decode 0 (((d + 1) :: ds).map (48 + ·))).length =
      .ok (some (state e ((trees ds (one (d + 1)) []).1 :: (trees ds (one (d + 1)) []).2))) := by
    unfold Lexer.exactly
    rw [starts]
    simp only
    rw [List.map_cons, decode_digit (by omega), List.length_cons, long]
    unfold Lexer.readOn
    rw [goes_first d h]
    exact on
  unfold Lexer.whole
  rw [goal]
  simp only
  rw [List.map_cons, decode_digit (by omega)] at read_ ⊢
  simp only
  rw [read_]
  show some (EcmaParse.Res.ok (St.result _ 0)) = _
  congr 2
  cases (trees ds (one (d + 1)) []).2 <;> rfl

/-! ## What the tree says -/

/-- The value of some digits. -/
def value (n : Nat) (ds : List Nat) : Nat := ds.foldl (fun n d => n * 10 + d) n

theorem digit_says (i d id : Nat) (h : d < 10) : decimalDigitOf (Finish.lexNode false 0 (digit i d) id).1 = some d :=
  each (P := fun d => decimalDigitOf (Finish.lexNode false 0 (digit i d) id).1 = some d) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d h

theorem more_says {t : Raw} {i d n id : Nat} (h : d < 10) (ht : ∀ id, decimalOf (Finish.lexNode false 0 t id).1 = some n) : decimalOf (Finish.lexNode false 0 (more t i d) id).1 = some (n * 10 + d) := by
  have said : decimalOf (.node id n%"DecimalDigits.2" 0 false 0 0 [(Finish.lexNode false 0 t (id + 1)).1, (Finish.lexNode false 0 (digit i d) (Finish.lexNode false 0 t (id + 1)).2).1] []) = some (n * 10 + d) := by
    unfold decimalOf
    rw [ht, digit_says i d _ h]
  exact said

theorem one_says {d : Nat} (h : d < 10) (id : Nat) : decimalOf (Finish.lexNode false 0 (one d) id).1 = some d :=
  (show decimalOf (Finish.lexNode false 0 (one d) id).1 = decimalDigitOf (Finish.lexNode false 0 (digit 0 d) (id + 1)).1 from rfl).trans (digit_says 0 d (id + 1) h)

theorem trees_say : ∀ (ds : List Nat) (t : Raw) (ts : List Raw) (n : Nat), (∀ d ∈ ds, d < 10) → (∀ id, decimalOf (Finish.lexNode false 0 t id).1 = some n) →
    ∀ id, decimalOf (Finish.lexNode false 0 (trees ds t ts).1 id).1 = some (value n ds)
  | [], _, _, _, _, ht => ht
  | d :: ds, _, _, _, all, ht => trees_say ds _ _ _ (fun x hx => all x (List.mem_cons_of_mem _ hx)) fun _ => more_says (all d List.mem_cons_self) ht

theorem whole_says {t : Raw} {n : Nat} (ht : ∀ id, decimalOf (Finish.lexNode false 0 t id).1 = some n) : wholeOf (Finish.lexNode false 0 (whole t) 0).1 = some n :=
  (show wholeOf (Finish.lexNode false 0 (whole t) 0).1 = decimalOf (Finish.lexNode false 0 t 4).1 from rfl).trans (ht 4)

theorem value_units : ∀ (ds : List Nat) (n : Nat), (ds.map (48 + ·)).foldl (fun n u => 10 * n + (u - 0x30)) n = value n ds
  | [], _ => rfl
  | d :: ds, n => by
    show (ds.map (48 + ·)).foldl (fun n u => 10 * n + (u - 0x30)) (10 * n + (48 + d - 48)) = value (n * 10 + d) ds
    rw [value_units ds, show 10 * n + (48 + d - 48) = n * 10 + d by omega]

/-- What is no source text and no pattern is parsed by the lexer of the texts. -/
theorem parses {E : Edition} (same : E.texts = lexer) {us : List Nat} {t : Raw} (h : lexer.whole n%"StringNumericLiteral" 0 (decode 0 us) = some (.ok (some t))) :
    E.ops.parse n%"StringNumericLiteral" 0 false us = .ok (Finish.lexNode false 0 t 0).1 := by
  show E.parse n%"StringNumericLiteral" 0 false us = _
  have text : E.text n%"StringNumericLiteral" 0 (decode 0 us) = some (.ok (some t)) := (show _ = E.texts.whole _ _ _ from rfl).trans (by rw [same]; exact h)
  unfold Edition.parse
  rw [show Edition.isUnitPattern n%"StringNumericLiteral" 0 = false from rfl]
  simp only [Bool.false_eq_true, ite_false]
  rw [text]; rfl

/-- A parser reads the decimal digits of every array index (§6.1.7) as that number: the standard's rules (§7.1.4.1) find just this number in the tree. -/
def ReadsIndices (parser : ParserOps) : Prop :=
  ∀ (us : List Nat) (n : Nat), Ecma.Terms.IsDecimal n us → n < 4294967295 → ∃ root, parser.parse n%"StringNumericLiteral" 0 false us = .ok root ∧ wholeOf root = some n

/-- **The parser of an edition reads the text of every array index as that number.** All that is asked of the edition is which lexer it has for texts that aren't source text. -/
theorem reads_index {E : Edition} (same : E.texts = lexer) {us : List Nat} {n : Nat} (is : Ecma.Terms.IsDecimal n us) (h : n < 10 ^ 10) :
    ∃ root, E.ops.parse n%"StringNumericLiteral" 0 false us = .ok root ∧ wholeOf root = some n := by
  obtain ⟨digits, some_, zero, folds⟩ := is
  obtain ⟨ds, rfl, small⟩ : ∃ ds : List Nat, us = ds.map (48 + ·) ∧ ∀ d ∈ ds, d < 10 := by
    refine ⟨us.map (· - 48), ?_, fun d hd => ?_⟩
    · rw [List.map_map]
      refine (List.map_id us).symm.trans (List.map_congr_left fun u hu => ?_)
      have := digits u hu
      show u = 48 + (u - 48); omega
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hd
      have := digits u hu; omega
  rw [value_units] at folds
  cases ds with
  | nil => exact absurd rfl some_
  | cons d ds =>
    cases d with
    | zero =>
      have := zero rfl
      cases ds with
      | cons d ds => cases this
      | nil =>
        have read_ : lexer.whole n%"StringNumericLiteral" 0 (decode 0 [48]) = some (.ok (some (IndexText.whole (one 0)))) := by kernel_computes
        exact ⟨_, parses same read_, by rw [whole_says (one_says (by decide))]; exact congrArg some folds⟩
    | succ d =>
      have hd := small (d + 1) List.mem_cons_self
      have rest (x) (hx : x ∈ ds) := small x (List.mem_cons_of_mem _ hx)
      have few : ds.length < 10 := by
        -- a number with more digits isn't below 10^10
        have big : ∀ (ds : List Nat) (n : Nat), n * 10 ^ ds.length ≤ value n ds := by
          intro ds
          induction ds with
          | nil => intro n; rw [List.length_nil, Nat.pow_zero, Nat.mul_one]; exact Nat.le_refl _
          | cons d ds ih =>
            intro n
            refine Nat.le_trans ?_ (ih (n * 10 + d))
            rw [List.length_cons, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]
            exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        have least := big ds (d + 1)
        rw [show value (d + 1) ds = n from by rw [← folds]; show _ = value (0 * 10 + (d + 1)) ds; rw [Nat.zero_mul, Nat.zero_add]] at least
        have : 10 ^ ds.length < 10 ^ 10 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos d)) least) h
        exact (Nat.pow_lt_pow_iff_right (by decide)).1 this
      refine ⟨_, parses same (finds (by omega) rest few), ?_⟩
      rw [whole_says (trees_say ds _ [] (d + 1) rest (one_says hd))]
      rw [← folds]
      show _ = some (value (0 * 10 + (d + 1)) ds)
      rw [Nat.zero_mul, Nat.zero_add]

/-- The parser that pages have, with Annex B, and the one without. -/
theorem annexB_reads : ReadsIndices EcmaParse.Es2026.AnnexB.edition.ops := fun _ _ is h => reads_index rfl is (Nat.lt_trans h (by decide))

theorem es2026_reads : ReadsIndices EcmaParse.Es2026.edition.ops := fun _ _ is h =>
  reads_index (show EcmaParse.Es2026.texts = EcmaParse.Es2026.AnnexB.texts by kernel_computes) is (Nat.lt_trans h (by decide))

/-- So ToUint32 (§7.1.7) finds the index that a name is, whatever the index. -/
theorem index_parsed {M : Model} {P : Machine.Program} (reads : ReadsIndices P.parser) (bits : 64 ≤ M.limits.bigIntBits) {s : M.Str} {n : Nat} (h : Prim.arrayIndex? s = some n) :
    parsedIndex P s = some n := by
  have is := (Ecma.Terms.indexBelow 10 4294967295 s n (by decide) (by decide) (by decide)).1 h
  obtain ⟨root, hp, hw⟩ := reads _ _ is.1 is.2
  have room : Nat.ble 64 M.limits.bigIntBits = true := by rw [Nat.ble_eq]; exact bits
  have below : Nat.blt n 4294967296 = true := by rw [Nat.blt_eq]; exact Nat.lt_trans is.2 (by decide)
  unfold parsedIndex
  rw [h, room]
  simp only
  rw [hp]
  simp only
  rw [hw]
  simp only
  rw [below]

end Facts.IndexText
