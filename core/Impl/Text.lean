import Spec
import Impl.Json
import Impl.Num
/-
Impl.Text: the program's text boundary, what the binaries read JSON text with and print JSON
values with. The printer is the compact String builder. The reader (`P.value`, `P.items`,
`P.members`) is `Spec.readJson` run on positions of the String itself (`String.Pos`, `get`/`next`
on its UTF-8 bytes) instead of on `s.toList`: no character list, no `length`/`take`/`drop`, string
literals pushed into one String. Invariant: at position `p` the Spec reader has `P.rest p`, the
characters of `s` from `p` on, left (`rest_next`: `rest p = p.get h :: rest (p.next h)`). Every
position reader is proved equal, mapped through `rest`, to its Spec function (`skipWs_rest`,
`str_rest`, `number_rest`, `all_rest`). A string literal gets fuel `s.length` instead of the
length of what is left; `string n r` with `r.length ≤ n` never runs out of fuel (`string_eq_strT`,
`string_fuel`), so the result is the same.
`readJson` runs that reader as a loop (`P.loop`): the open arrays and objects are a list of frames
on the heap, each with the items or members read so far in an Array and the fuel its recursive call
had; a value read is pushed into its frame, a closing bracket pops the frame. Stack depth is then
independent of the number of items and of the nesting depth. `loop_eq`: the loop equals the
recursive reader continued by the frames (`after`), step by step; a step budget bounds the loop and,
should it run out, the recursive reader finishes the rest (it never does: a step reads a character).
Contracts: `readJson_eq` (`readJson s = Spec.readJson s` on every input) and `showJson_eq`
(`showJson j = Spec.Json.compact j`).
-/
namespace Impl
namespace Text

open Spec.Read

theorem hex4_len {cs r : List Char} {u : Nat} (h : hex4 cs = some (u, r)) :
    r.length + 4 ≤ cs.length := by
  match cs, h with
  | a :: b :: c :: d :: r', h =>
    revert h; simp only [hex4]
    cases hexDigit a <;> cases hexDigit b <;> cases hexDigit c <;> cases hexDigit d <;>
      simp [bind, Option.bind, pure]
    rintro _ rfl
    simp

theorem unicodeEscape_len {cs r : List Char} {c : Char} (h : unicodeEscape cs = some (c, r)) :
    r.length < cs.length := by
  cases hp : hex4 cs with
  | none => simp [unicodeEscape, hp, bind, Option.bind] at h
  | some p =>
    obtain ⟨u, r1⟩ := p
    have h1 := hex4_len hp
    simp only [unicodeEscape, hp, bind, Option.bind] at h
    split at h
    · split at h
      · rename_i r' 
        cases hq : hex4 r' with
        | none => simp [hq] at h
        | some q =>
          obtain ⟨l, r2⟩ := q
          have h2 := hex4_len hq
          simp only [hq] at h
          split at h
          · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            simp only [List.length_cons] at h1
            omega
          · contradiction
      · contradiction
    · split at h
      · contradiction
      · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        omega

/-- The rest of a string literal after its opening quote, its characters (after those in `acc`,
reversed) and the text after the closing quote; no fuel. -/
def strT (acc : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: r => some (acc.reverse, r)
  | '\\' :: 'u' :: r =>
    match h : unicodeEscape r with
    | none => none
    | some (c, r') =>
      have : r'.length < r.length := unicodeEscape_len h
      strT (c :: acc) r'
  | '\\' :: e :: r =>
    match escapeChar e with
    | none => none
    | some c => strT (c :: acc) r
  | '\\' :: [] => none
  | c :: r => if c.toNat < 0x20 then none else strT (c :: acc) r
termination_by r => r.length
decreasing_by all_goals (simp only [List.length_cons]; omega)


theorem string_eq_strT (n : Nat) : ∀ (acc r : List Char), r.length ≤ n →
    strT acc r = (string n r).map (fun p => (acc.reverse ++ p.1, p.2)) := by
  induction n with
  | zero => intro acc r h; match r, h with | [], _ => simp [strT, string]
  | succ n ih =>
    intro acc r h
    rw [strT.eq_def]
    split
    · simp [string]
    · simp [string]
    · rename_i r hr
      simp only [List.length_cons] at h
      simp only [string, bind, Option.bind]
      split
      · rename_i hu; simp [hu]
      · rename_i c r' hu
        simp only [hu]
        rw [ih _ r' (by have := unicodeEscape_len hu; omega)]
        cases string n r' <;> simp
    · rename_i e r hne
      simp only [List.length_cons] at h
      have : string (n + 1) ('\\' :: e :: r) = (do
          let c ← escapeChar e
          let (s, r') ← string n r
          pure (c :: s, r')) := by
        rw [string]; exact hne
      rw [this]
      cases escapeChar e with
      | none => simp [bind, Option.bind]
      | some c =>
        simp only [bind, Option.bind]
        rw [ih _ r (by omega)]
        cases string n r <;> simp
    · simp [string]
    · rename_i c r h1 h2 h3 h4
      simp only [List.length_cons] at h
      have : string (n + 1) (c :: r) = (if c.toNat < 0x20 then none else do
          let (s, r') ← string n r
          pure (c :: s, r')) := by
        rw [string] <;> first | assumption | (intro hc; subst hc; cases r with
          | nil => exact h4 rfl rfl
          | cons e r => exact h3 e r rfl rfl)
      rw [this]
      split
      · rfl
      · simp only [bind, Option.bind]
        rw [ih _ r (by omega)]
        cases string n r <;> simp

namespace P
variable {s : String}

/-- The characters of `s` from `p` on: what the Spec reader has left when the position is `p`. -/
def rest (p : s.Pos) : List Char := (s.sliceFrom p).copy.toList

theorem rest_end : rest s.endPos = [] := by
  simp [rest]

theorem rest_next (p : s.Pos) (h : p ≠ s.endPos) :
    rest p = p.get h :: rest (p.next h) := by
  have := (p.splits).eq_right (p.splits_next_right h)
  simp only [rest, this, String.toList_append, String.toList_singleton, List.singleton_append]

theorem rest_start (s : String) : rest s.startPos = s.toList := by
  simp [rest]

theorem rest_length_le (p : s.Pos) : (rest p).length ≤ s.length := by
  have h := congrArg String.toList (p.splits).eq_append
  rw [String.toList_append] at h
  rw [← String.length_toList, h, List.length_append]
  simp only [rest]; omega

theorem rest_eq_nil (p : s.Pos) : rest p = [] ↔ p = s.endPos := by
  by_cases h : p = s.endPos
  · subst h; simp [rest_end]
  · rw [rest_next p h]; simp [h]

def skipWs (p : s.Pos) : s.Pos :=
  if h : p = s.endPos then p
  else if isWs (p.get h) then skipWs (p.next h) else p
termination_by p
decreasing_by exact String.Pos.lt_next

theorem skipWs_rest (p : s.Pos) : rest (skipWs p) = Spec.Read.skipWs (rest p) := by
  rw [skipWs]
  split
  · rename_i h; subst h; simp [rest_end, Spec.Read.skipWs]
  · rename_i h
    rw [rest_next p h, Spec.Read.skipWs]
    by_cases hw : isWs (p.get h)
    · simp only [hw, ite_true]; exact skipWs_rest (p.next h)
    · simp only [hw]; exact rest_next p h
termination_by p
decreasing_by exact String.Pos.lt_next

/-- The characters `l` at `p`, and the position after them. -/
def lit : List Char → s.Pos → Option s.Pos
  | [], p => some p
  | c :: l, p => if h : p = s.endPos then none else if p.get h = c then lit l (p.next h) else none

theorem lit_some : ∀ (l : List Char) (p q : s.Pos), lit l p = some q → rest p = l ++ rest q
  | [], p, q, h => by simp [lit] at h; subst h; rfl
  | c :: l, p, q, h => by
    simp only [lit] at h
    split at h
    · contradiction
    · rename_i hp
      split at h
      · rename_i hc; rw [rest_next p hp, lit_some l _ q h, hc]; rfl
      · contradiction

theorem lit_none : ∀ (l : List Char) (p : s.Pos), lit l p = none → ∀ r, rest p ≠ l ++ r
  | [], p, h, _ => by simp [lit] at h
  | c :: l, p, h, r => by
    simp only [lit] at h
    split at h
    · rename_i hp; subst hp; simp [rest_end]
    · rename_i hp
      rw [rest_next p hp]
      split at h
      · rename_i hc; intro he; simp only [List.cons_append, List.cons.injEq] at he
        exact lit_none l _ h r he.2
      · rename_i hc; intro he; simp only [List.cons_append, List.cons.injEq] at he
        exact hc he.1

def hexP (p : s.Pos) : Option (Nat × s.Pos) :=
  if h : p = s.endPos then none else (hexDigit (p.get h)).map (fun d => (d, p.next h))

def hex1 : List Char → Option (Nat × List Char)
  | [] => none
  | c :: r => (hexDigit c).map (fun d => (d, r))

theorem hex1_none {l : List Char} (h : hex1 l = none) :
    l = [] ∨ ∃ c r, l = c :: r ∧ hexDigit c = none := by
  cases l with
  | nil => exact Or.inl rfl
  | cons c r => right; refine ⟨c, r, rfl, ?_⟩; simp only [hex1] at h; cases hc : hexDigit c <;> simp_all

theorem h1n {l : List Char} (h : hex1 l = none) : Spec.Read.hex4 l = none := by
  rcases hex1_none h with rfl | ⟨e, r, rfl, he⟩
  · simp [Spec.Read.hex4]
  · rcases r with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [Spec.Read.hex4, he, bind, Option.bind]

theorem h2n {l : List Char} {a : Char} {x : Nat} (ha : hexDigit a = some x) (h : hex1 l = none) :
    Spec.Read.hex4 (a :: l) = none := by
  rcases hex1_none h with rfl | ⟨e, r, rfl, he⟩
  · simp [Spec.Read.hex4]
  · rcases r with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [Spec.Read.hex4, ha, he, bind, Option.bind]

theorem h3n {l : List Char} {a b : Char} {x y : Nat} (ha : hexDigit a = some x)
    (hb : hexDigit b = some y) (h : hex1 l = none) : Spec.Read.hex4 (a :: b :: l) = none := by
  rcases hex1_none h with rfl | ⟨e, r, rfl, he⟩
  · simp [Spec.Read.hex4]
  · rcases r with _ | ⟨_, _⟩ <;> simp [Spec.Read.hex4, ha, hb, he, bind, Option.bind]

theorem h4n {l : List Char} {a b c : Char} {x y z : Nat} (ha : hexDigit a = some x)
    (hb : hexDigit b = some y) (hc : hexDigit c = some z) (h : hex1 l = none) :
    Spec.Read.hex4 (a :: b :: c :: l) = none := by
  rcases hex1_none h with rfl | ⟨e, r, rfl, he⟩
  · simp [Spec.Read.hex4]
  · simp [Spec.Read.hex4, ha, hb, hc, he, bind, Option.bind]

theorem hexP_some {p q : s.Pos} {d : Nat} (h : hexP p = some (d, q)) :
    ∃ c, rest p = c :: rest q ∧ hexDigit c = some d := by
  simp only [hexP] at h
  split at h
  · contradiction
  · rename_i hp
    cases hc : hexDigit (p.get hp) with
    | none => simp [hc] at h
    | some e =>
      simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rest_next p hp, hc⟩

theorem hexP_rest (p : s.Pos) : (hexP p).map (fun x => (x.1, rest x.2)) = hex1 (rest p) := by
  simp only [hexP]
  by_cases h : p = s.endPos
  · subst h; simp [rest_end, hex1]
  · rw [rest_next p h]; simp only [h, dite_false, hex1]
    cases hexDigit (p.get h) <;> simp

def hex4 (p : s.Pos) : Option (Nat × s.Pos) :=
  match hexP p with
  | none => none
  | some (a, p) => match hexP p with
    | none => none
    | some (b, p) => match hexP p with
      | none => none
      | some (c, p) => match hexP p with
        | none => none
        | some (d, p) => some (((a * 16 + b) * 16 + c) * 16 + d, p)

theorem hexP_none {p : s.Pos} (h : hexP p = none) : hex1 (rest p) = none := by
  have := hexP_rest p; rw [h] at this; exact this.symm

theorem hex4_rest (p : s.Pos) :
    (hex4 p).map (fun x => (x.1, rest x.2)) = Spec.Read.hex4 (rest p) := by
  rw [hex4]
  cases h1 : hexP p with
  | none => simp [h1n (hexP_none h1)]
  | some x =>
    obtain ⟨a, p1⟩ := x
    obtain ⟨ca, ra, ha⟩ := hexP_some h1
    simp only [ra]
    cases h2 : hexP p1 with
    | none => simp [h2n ha (hexP_none h2)]
    | some x =>
      obtain ⟨b, p2⟩ := x
      obtain ⟨cb, rb, hb⟩ := hexP_some h2
      simp only [rb]
      cases h3 : hexP p2 with
      | none => simp [h3n ha hb (hexP_none h3)]
      | some x =>
        obtain ⟨c, p3⟩ := x
        obtain ⟨cc, rc, hc⟩ := hexP_some h3
        simp only [rc]
        cases h4 : hexP p3 with
        | none => simp [h4n ha hb hc (hexP_none h4)]
        | some x =>
          obtain ⟨d, p4⟩ := x
          obtain ⟨cd, rd, hd⟩ := hexP_some h4
          simp [rd, Spec.Read.hex4, ha, hb, hc, hd, bind, Option.bind, pure]

def uesc (p : s.Pos) : Option (Char × s.Pos) :=
  match hex4 p with
  | none => none
  | some (u, r) =>
    if 0xD800 ≤ u ∧ u < 0xDC00 then
      match lit ['\\', 'u'] r with
      | none => none
      | some r' => match hex4 r' with
        | none => none
        | some (l, r'') =>
          if 0xDC00 ≤ l ∧ l < 0xE000 then
            some (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (l - 0xDC00)), r'')
          else none
    else if 0xDC00 ≤ u ∧ u < 0xE000 then none
    else some (Char.ofNat u, r)

theorem hex4_some {p q : s.Pos} {u : Nat} (h : hex4 p = some (u, q)) :
    Spec.Read.hex4 (rest p) = some (u, rest q) := by
  rw [← hex4_rest, h]; rfl

theorem hex4_none {p : s.Pos} (h : hex4 p = none) : Spec.Read.hex4 (rest p) = none := by
  rw [← hex4_rest, h]; rfl

theorem uesc_rest (p : s.Pos) :
    (uesc p).map (fun x => (x.1, rest x.2)) = unicodeEscape (rest p) := by
  rw [uesc, unicodeEscape]
  cases h1 : hex4 p with
  | none => simp [hex4_none h1, bind, Option.bind]
  | some x =>
    obtain ⟨u, r⟩ := x
    simp only [hex4_some h1, bind, Option.bind]
    split
    · cases h2 : lit ['\\', 'u'] r with
      | none =>
        have := lit_none _ _ h2
        simp only [Option.map_none]
        split
        · rename_i r' heq; exact absurd heq (this r')
        · rfl
      | some r' =>
        rw [lit_some _ _ _ h2]
        simp only [List.cons_append, List.nil_append]
        cases h3 : hex4 r' with
        | none => simp [hex4_none h3]
        | some y =>
          obtain ⟨l, r''⟩ := y
          simp only [hex4_some h3]
          split <;> simp [pure]
    · split <;> simp [pure]

/-- `Spec.Read.string` on positions, the characters pushed onto `acc`. -/
def str : Nat → String → s.Pos → Option (String × s.Pos)
  | 0, _, _ => none
  | n + 1, acc, p =>
    if h : p = s.endPos then none
    else
      let c := p.get h
      let q := p.next h
      if c = '"' then some (acc, q)
      else if c = '\\' then
        if h2 : q = s.endPos then none
        else
          let e := q.get h2
          let q2 := q.next h2
          if e = 'u' then
            match uesc q2 with
            | none => none
            | some (c', q3) => str n (acc.push c') q3
          else
            match escapeChar e with
            | none => none
            | some c' => str n (acc.push c') q2
      else if c.toNat < 0x20 then none
      else str n (acc.push c) q

theorem str_rest : ∀ (n : Nat) (acc : String) (p : s.Pos),
    (str n acc p).map (fun x => (x.1.toList, rest x.2)) =
      (Spec.Read.string n (rest p)).map (fun x => (acc.toList ++ x.1, x.2))
  | 0, acc, p => by simp [str, Spec.Read.string]
  | n + 1, acc, p => by
    simp only [str]
    by_cases h : p = s.endPos
    · subst h; simp [rest_end, Spec.Read.string]
    rw [rest_next p h]; simp only [h, dite_false]
    generalize hc : p.get h = c
    generalize hq : p.next h = q
    by_cases c1 : c = '"'
    · subst c1; simp [Spec.Read.string]
    simp only [c1, if_false]
    by_cases c2 : c = '\\'
    · subst c2
      simp only [if_true]
      by_cases h2 : q = s.endPos
      · subst h2; simp [rest_end, Spec.Read.string]
      rw [rest_next q h2]; simp only [h2, dite_false]
      generalize he : q.get h2 = e
      generalize hq2 : q.next h2 = q2
      by_cases e1 : e = 'u'
      · subst e1
        simp only [if_true, Spec.Read.string]
        rw [← uesc_rest q2]
        cases uesc q2 with
        | none => simp [bind, Option.bind]
        | some x =>
          obtain ⟨c', q3⟩ := x
          simp only [Option.map_some, bind, Option.bind]
          rw [str_rest n (acc.push c') q3]
          cases Spec.Read.string n (rest q3) <;> simp
      · simp only [e1, if_false]
        have : Spec.Read.string (n + 1) ('\\' :: e :: rest q2) = (do
            let c ← escapeChar e
            let (s, r') ← Spec.Read.string n (rest q2)
            pure (c :: s, r')) := by
          rw [Spec.Read.string]; exact e1
        rw [this]
        cases escapeChar e with
        | none => simp [bind, Option.bind]
        | some c' =>
          simp only [bind, Option.bind]
          rw [str_rest n (acc.push c') q2]
          cases Spec.Read.string n (rest q2) <;> simp
    · simp only [c2, if_false]
      have : Spec.Read.string (n + 1) (c :: rest q) = (if c.toNat < 0x20 then none else do
          let (s, r') ← Spec.Read.string n (rest q)
          pure (c :: s, r')) := by
        rw [Spec.Read.string] <;> (intros; simp_all)
      rw [this]
      split
      · rfl
      · simp only [bind, Option.bind]
        rw [str_rest n (acc.push c) q]
        cases Spec.Read.string n (rest q) <;> simp

/-- `List.span.loop isDigit` on positions. -/
def spanD (p : s.Pos) (acc : List Char) : List Char × s.Pos :=
  if h : p = s.endPos then (acc.reverse, p)
  else if isDigit (p.get h) then spanD (p.next h) (p.get h :: acc) else (acc.reverse, p)
termination_by p
decreasing_by exact String.Pos.lt_next

theorem spanD_rest (p : s.Pos) (acc : List Char) :
    List.span.loop isDigit (rest p) acc = ((spanD p acc).1, rest (spanD p acc).2) := by
  rw [spanD]
  by_cases h : p = s.endPos
  · subst h; simp [rest_end, List.span.loop]
  · rw [rest_next p h]; simp only [h, dite_false, List.span.loop]
    by_cases hd : isDigit (p.get h)
    · simp only [hd, ite_true]; exact spanD_rest (p.next h) _
    · simp only [hd]; simp [rest_next p h]
termination_by p
decreasing_by exact String.Pos.lt_next

theorem span_rest (p : s.Pos) :
    (rest p).span isDigit = ((spanD p []).1, rest (spanD p []).2) := spanD_rest p []

def fraction (p : s.Pos) : Option (List Char × s.Pos) :=
  if h : p = s.endPos then some ([], p)
  else if p.get h = '.' then
    let x := spanD (p.next h) []
    if x.1 = [] then none else some x
  else some ([], p)

theorem fraction_rest (p : s.Pos) :
    (fraction p).map (fun x => (x.1, rest x.2)) = Spec.Read.fraction (rest p) := by
  simp only [fraction]
  by_cases h : p = s.endPos
  · subst h; simp [rest_end, Spec.Read.fraction]
  · rw [rest_next p h]; simp only [h, dite_false]
    by_cases hc : p.get h = '.'
    · simp only [hc, ite_true, Spec.Read.fraction, span_rest]
      split <;> simp
    · simp only [hc, if_false, Option.map_some]
      rw [Spec.Read.fraction]
      · simp [rest_next p h]
      · intro r hr; exact hc (List.cons.inj hr).1

/-- The exponent's sign after `e`/`E`, and the position after it. -/
def esign (q : s.Pos) : Int × s.Pos :=
  if h : q = s.endPos then (1, q)
  else if q.get h = '-' then (-1, q.next h)
  else if q.get h = '+' then (1, q.next h)
  else (1, q)

def exponent (p : s.Pos) : Option (Int × s.Pos) :=
  if h : p = s.endPos then some (0, p)
  else
    let c := p.get h
    if c = 'e' ∨ c = 'E' then
      let sg := esign (p.next h)
      let x := spanD sg.2 []
      if x.1 = [] then none else some (sg.1 * digitsVal x.1, x.2)
    else some (0, p)

theorem spanD_end (acc : List Char) : spanD s.endPos acc = (acc.reverse, s.endPos) := by
  rw [spanD]; simp

theorem exponent_rest (p : s.Pos) :
    (exponent p).map (fun x => (x.1, rest x.2)) = Spec.Read.exponent (rest p) := by
  simp only [exponent]
  by_cases h : p = s.endPos
  · subst h; simp [rest_end, Spec.Read.exponent]
  · rw [rest_next p h]; simp only [h, dite_false, Spec.Read.exponent]
    generalize hc : p.get h = c
    generalize hq : p.next h = q
    split
    · simp only [esign]
      by_cases h2 : q = s.endPos
      · subst h2
        rw [rest_end]
        simp [spanD_end, List.span, List.span.loop]
      · rw [rest_next q h2]; simp only [h2, dite_false]
        by_cases d1 : q.get h2 = '-'
        · rw [d1, Spec.Read.exponent.match_1.eq_1]
          simp only [ite_true, span_rest]; split <;> simp
        · by_cases d2 : q.get h2 = '+'
          · rw [d2, Spec.Read.exponent.match_1.eq_2]
            simp only [span_rest, show ('+' = '-') = False from by decide, if_false, ite_true]
            split <;> simp
          · rw [Spec.Read.exponent.match_1.eq_3 _ _ _ _ _ (by simp [d1]) (by simp [d2])]
            simp only [d1, d2, if_false]
            rw [← rest_next q h2, span_rest]; split <;> simp
    · simp [rest_next p h, hc, hq]

/-- The number's sign, and the position after it. -/
def nsign (p : s.Pos) : Int × s.Pos :=
  if h : p = s.endPos then (1, p)
  else if p.get h = '-' then (-1, p.next h)
  else (1, p)

/-- The text of a number literal from `p0` to `p`: the bytes of `s` between them, copied once. -/
def litText (p0 p : s.Pos) : String :=
  if h : p0 ≤ p then (s.slice p0 p h).copy
  else Spec.strOf ((rest p0).take ((rest p0).length - (rest p).length))

theorem litText_eq (p0 p : s.Pos) :
    litText p0 p = Spec.strOf ((rest p0).take ((rest p0).length - (rest p).length)) := by
  unfold litText
  split
  · rename_i h
    obtain ⟨t1, t2, h1, h2⟩ := String.copy_slice_eq_iff_splits.mp ⟨h, rfl⟩
    have e1 : rest p0 = ((s.slice p0 p h).copy ++ t2).toList := by rw [rest, h1.copy_sliceFrom_eq]
    have e2 : rest p = t2.toList := by rw [rest, h2.copy_sliceFrom_eq]
    rw [e1, e2, String.toList_append, List.length_append, Nat.add_sub_cancel,
      List.take_left' rfl]
    apply String.ext
    rw [Spec.strOf_eq, String.toList_ofList]
  · rfl

/-- `Spec.Read.number` on positions as the Spec writes it (the reference for `number`). -/
def numberSpec (p0 : s.Pos) : Option (Spec.Json × s.Pos) :=
  let sg := nsign p0
  let x := spanD sg.2 []
  let int := x.1
  if int = [] ∨ (2 ≤ int.length ∧ int.head? = some '0') then none
  else
    match fraction x.2 with
    | none => none
    | some (frac, p) =>
      match exponent p with
      | none => none
      | some (e, p) =>
        if bigExponent ≤ e.natAbs then
          some (.numLit (Spec.strOf ((rest p0).take ((rest p0).length - (rest p).length))), p)
        else
          let m : Nat := digitsVal (int ++ frac)
          let k : Int := e - frac.length
          if 0 ≤ k then some (.num (sg.1 * Int.ofNat (m * 10 ^ k.toNat)) 0, p)
          else some (.num (sg.1 * Int.ofNat m) (-k).toNat, p)

/-- A number: the literal of a big exponent copied from the text, the value of the digits by
halves (`Impl.Num.val`). -/
def number (p0 : s.Pos) : Option (Spec.Json × s.Pos) :=
  let sg := nsign p0
  let x := spanD sg.2 []
  let int := x.1
  if int = [] ∨ (2 ≤ int.length ∧ int.head? = some '0') then none
  else
    match fraction x.2 with
    | none => none
    | some (frac, p) =>
      match exponent p with
      | none => none
      | some (e, p) =>
        if bigExponent ≤ e.natAbs then
          some (.numLit (litText p0 p), p)
        else
          let m : Nat := Impl.Num.val (int ++ frac)
          let k : Int := e - frac.length
          if 0 ≤ k then some (.num (sg.1 * Int.ofNat (m * 10 ^ k.toNat)) 0, p)
          else some (.num (sg.1 * Int.ofNat m) (-k).toNat, p)

theorem number_eq (p0 : s.Pos) : number p0 = numberSpec p0 := by
  simp only [number, numberSpec, litText_eq, Impl.Num.val_eq]

theorem number_tail (t : List Char) (sg : Int) (q : s.Pos) :
    Option.map (fun (x : Spec.Json × s.Pos) => (x.1, rest x.2))
      (let x := spanD q []
       if x.1 = [] ∨ (2 ≤ x.1.length ∧ x.1.head? = some '0') then none
       else
        match fraction x.2 with
        | none => none
        | some (frac, p) =>
          match exponent p with
          | none => none
          | some (e, p) =>
            if bigExponent ≤ e.natAbs then
              some (.numLit (Spec.strOf (t.take (t.length - (rest p).length))), p)
            else
              let m : Nat := digitsVal (x.1 ++ frac)
              let k : Int := e - frac.length
              if 0 ≤ k then some (Spec.Json.num (sg * Int.ofNat (m * 10 ^ k.toNat)) 0, p)
              else some (Spec.Json.num (sg * Int.ofNat m) (-k).toNat, p)) =
    ((let x := (spanD q []).1
     if x = [] ∨ (2 ≤ x.length ∧ x.head? = some '0') then none
     else do
      let (frac, cs) ← Spec.Read.fraction (rest (spanD q []).2)
      let (e, cs) ← Spec.Read.exponent cs
      if bigExponent ≤ e.natAbs then pure (.numLit (Spec.strOf (t.take (t.length - cs.length))), cs)
      else
        let m : Nat := digitsVal (x ++ frac)
        let k : Int := e - frac.length
        if 0 ≤ k then pure (Spec.Json.num (sg * Int.ofNat (m * 10 ^ k.toNat)) 0, cs)
        else pure (Spec.Json.num (sg * Int.ofNat m) (-k).toNat, cs)) : Option (Spec.Json × List Char)) := by
  simp only []
  split
  · rfl
  · rw [← fraction_rest]
    cases fraction (spanD q []).2 with
    | none => rfl
    | some y =>
      obtain ⟨frac, p1⟩ := y
      simp only [Option.map_some, bind, Option.bind]
      rw [← exponent_rest]
      cases exponent p1 with
      | none => rfl
      | some z =>
        obtain ⟨e, p2⟩ := z
        simp only [Option.map_some]
        split
        · rfl
        · split <;> rfl

theorem number_rest (p : s.Pos) :
    (number p).map (fun x => (x.1, rest x.2)) = Spec.Read.number (rest p) := by
  rw [number_eq]
  simp only [numberSpec, Spec.Read.number, nsign]
  by_cases h : p = s.endPos
  · subst h; rw [rest_end]; simp [spanD_end, List.span, List.span.loop]
  have hs := span_rest p
  have key := number_tail (s := s) (p.get h :: rest (p.next h))
  rw [rest_next p h] at hs ⊢
  simp only [h, dite_false]
  by_cases d : p.get h = '-'
  · simp only [d, ↓reduceIte] at key ⊢
    simp only [span_rest]
    exact key (-1) _
  · simp only [d, if_false]
    rw [Spec.Json.litSign.match_1.eq_2 _ _ _ _ (by simp [d])]
    rw [hs]
    exact key 1 _

theorem rest_cons {P : s.Pos} {c : Char} {r : List Char} (h : rest P = c :: r) :
    ∃ hP : P ≠ s.endPos, P.get hP = c ∧ rest (P.next hP) = r := by
  by_cases hP : P = s.endPos
  · subst hP; rw [rest_end] at h; cases h
  · rw [rest_next P hP] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    exact ⟨hP, h1, h2⟩

theorem lit_of_rest : ∀ (l : List Char) (q : s.Pos) (r : List Char), rest q = l ++ r →
    ∃ q', lit l q = some q' ∧ rest q' = r
  | [], q, r, h => ⟨q, rfl, h⟩
  | c :: l, q, r, h => by
    obtain ⟨hq, hc, hr⟩ := rest_cons h
    obtain ⟨q', h1, h2⟩ := lit_of_rest l (q.next hq) r hr
    exact ⟨q', by simp [lit, hq, hc, h1], h2⟩

theorem number_nondigit {c : Char} (r : List Char) (h1 : c ≠ '-') (h2 : isDigit c = false) :
    Spec.Read.number (c :: r) = none := by
  rw [Spec.Read.number]
  simp [List.span, List.span.loop, h2]
  intro _ h; exact h1 (List.cons.inj h).1

theorem string_fuel {r : List Char} {n : Nat} (h : r.length ≤ n) :
    Spec.Read.string n r = Spec.Read.string r.length r := by
  have a := string_eq_strT n [] r h
  have b := string_eq_strT r.length [] r (Nat.le_refl _)
  rw [a] at b
  cases h1 : Spec.Read.string n r <;> cases h2 : Spec.Read.string r.length r <;> simp_all
  exact Prod.ext b.1 b.2

theorem str_lift (q : s.Pos) :
    (str s.length "" q).map (fun x => (Spec.Json.str x.1, rest x.2)) =
      (Spec.Read.string (rest q).length (rest q)).map
        (fun x => (Spec.Json.str (Spec.strOf x.1), x.2)) := by
  rw [← string_fuel (rest_length_le q)]
  have := str_rest s.length "" q
  cases h1 : str s.length "" q with
  | none =>
    rw [h1] at this
    cases h2 : Spec.Read.string s.length (rest q) with
    | none => rfl
    | some y => rw [h2] at this; simp at this
  | some x =>
    rw [h1] at this
    cases h2 : Spec.Read.string s.length (rest q) with
    | none => rw [h2] at this; simp at this
    | some y =>
      rw [h2] at this
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, String.toList_empty,
        List.nil_append] at this
      obtain ⟨h3, h4⟩ := this
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Spec.Json.str.injEq]
      refine ⟨?_, h4⟩
      apply String.ext
      rw [Spec.strOf_eq, String.toList_ofList, h3]

mutual
/-- `Spec.Read.value` on positions. -/
def value : Nat → s.Pos → Option (Spec.Json × s.Pos)
  | 0, _ => none
  | n + 1, p0 =>
    let p := skipWs p0
    if h : p = s.endPos then none
    else
      let c := p.get h
      let q := p.next h
      if c = 'n' then (lit ['u', 'l', 'l'] q).map fun r => (.null, r)
      else if c = 't' then (lit ['r', 'u', 'e'] q).map fun r => (.bool true, r)
      else if c = 'f' then (lit ['a', 'l', 's', 'e'] q).map fun r => (.bool false, r)
      else if c = '"' then (str s.length "" q).map fun x => (.str x.1, x.2)
      else if c = '[' then
        let q1 := skipWs q
        if h1 : q1 = s.endPos then (items n q).map fun x => (.arr x.1, x.2)
        else if q1.get h1 = ']' then some (.arr .nil, q1.next h1)
        else (items n q).map fun x => (.arr x.1, x.2)
      else if c = '{' then
        let q1 := skipWs q
        if h1 : q1 = s.endPos then (members n q).map fun x => (.obj x.1, x.2)
        else if q1.get h1 = '}' then some (.obj .nil, q1.next h1)
        else (members n q).map fun x => (.obj x.1, x.2)
      else number p

/-- `Spec.Read.items` on positions. -/
def items : Nat → s.Pos → Option (Spec.Json.Items × s.Pos)
  | 0, _ => none
  | n + 1, p =>
    match value n p with
    | none => none
    | some (v, q) =>
      let q := skipWs q
      if h : q = s.endPos then none
      else if q.get h = ',' then
        match items n (q.next h) with
        | none => none
        | some (is, r) => some (.cons v is, r)
      else if q.get h = ']' then some (.cons v .nil, q.next h)
      else none

/-- `Spec.Read.members` on positions. -/
def members : Nat → s.Pos → Option (Spec.Json.Members × s.Pos)
  | 0, _ => none
  | n + 1, p0 =>
    let p := skipWs p0
    if h : p = s.endPos then none
    else if p.get h = '"' then
      match str s.length "" (p.next h) with
      | none => none
      | some (k, q) =>
        let q := skipWs q
        if h2 : q = s.endPos then none
        else if q.get h2 = ':' then
          match value n (q.next h2) with
          | none => none
          | some (v, r) =>
            let r := skipWs r
            if h3 : r = s.endPos then none
            else if r.get h3 = ',' then
              match members n (r.next h3) with
              | none => none
              | some (ms, r') => some (.cons k v ms, r')
            else if r.get h3 = '}' then some (.cons k v .nil, r.next h3)
            else none
        else none
    else none
end

theorem value_succ (n : Nat)
    (hi : ∀ p : s.Pos, (items n p).map (fun x => (x.1, rest x.2)) = Spec.Read.items n (rest p))
    (hm : ∀ p : s.Pos, (members n p).map (fun x => (x.1, rest x.2)) = Spec.Read.members n (rest p))
    (p : s.Pos) :
    (value (n + 1) p).map (fun x => (x.1, rest x.2)) = Spec.Read.value (n + 1) (rest p) := by
  rw [Spec.Read.value, ← skipWs_rest]
  generalize hP : skipWs p = P
  split
  · rename_i r heq
    obtain ⟨h, hc, hr⟩ := rest_cons heq
    obtain ⟨q', hl, hq'⟩ := lit_of_rest ['u', 'l', 'l'] _ r hr
    simp +decide only [value, hP, dif_neg h, hc, ↓reduceIte, hl, Option.map_some, hq']
  · rename_i r heq
    obtain ⟨h, hc, hr⟩ := rest_cons heq
    obtain ⟨q', hl, hq'⟩ := lit_of_rest ['r', 'u', 'e'] _ r hr
    simp +decide only [value, hP, dif_neg h, hc, ↓reduceIte, hl, Option.map_some, hq']
  · rename_i r heq
    obtain ⟨h, hc, hr⟩ := rest_cons heq
    obtain ⟨q', hl, hq'⟩ := lit_of_rest ['a', 'l', 's', 'e'] _ r hr
    simp +decide only [value, hP, dif_neg h, hc, ↓reduceIte, hl, Option.map_some, hq']
  · rename_i r heq
    obtain ⟨h, hc, hr⟩ := rest_cons heq
    simp +decide only [value, hP, dif_neg h, hc, ↓reduceIte]
    rw [Option.map_map]
    have := str_lift (P.next h)
    rw [hr] at this
    exact this
  · rename_i r heq
    obtain ⟨h, hc, hr⟩ := rest_cons heq
    simp +decide only [value, hP, dif_neg h, hc, ↓reduceIte]
    rw [← hr, ← skipWs_rest]
    by_cases h1 : skipWs (P.next h) = s.endPos
    · simp only [h1, dite_true, rest_end, ← hi, Option.map_map]; rfl
    · rw [rest_next _ h1]; simp only [dif_neg h1]
      by_cases c1 : (skipWs (P.next h)).get h1 = ']'
      · rw [c1]; simp
      · simp only [c1, if_false]
        split
        · rename_i heq2; exact absurd (List.cons.inj heq2).1 c1
        · simp only [← hi, Option.map_map]; rfl
  · rename_i r heq
    obtain ⟨h, hc, hr⟩ := rest_cons heq
    simp +decide only [value, hP, dif_neg h, hc, ↓reduceIte]
    rw [← hr, ← skipWs_rest]
    by_cases h1 : skipWs (P.next h) = s.endPos
    · simp only [h1, dite_true, rest_end, ← hm, Option.map_map]; rfl
    · rw [rest_next _ h1]; simp only [dif_neg h1]
      by_cases c1 : (skipWs (P.next h)).get h1 = '}'
      · rw [c1]; simp
      · simp only [c1, if_false]
        split
        · rename_i heq2; exact absurd (List.cons.inj heq2).1 c1
        · simp only [← hm, Option.map_map]; rfl
  · rename_i hn ht hf hq hb hbr
    simp only [value, hP]
    by_cases h : P = s.endPos
    · subst h; simp [rest_end, Spec.Read.number, List.span, List.span.loop]
    simp only [dif_neg h]
    have hrP := rest_next P h
    generalize hc : P.get h = c at hrP
    by_cases cn : c = 'n'
    · subst cn
      cases hl : lit ['u', 'l', 'l'] (P.next h) with
      | none => simp only [Option.map_none, ↓reduceIte, hrP]; exact (number_nondigit _ (by decide) (by decide)).symm
      | some q' => exact absurd (by rw [hrP, lit_some _ _ _ hl]; rfl) (hn (rest q'))
    by_cases ct : c = 't'
    · subst ct
      cases hl : lit ['r', 'u', 'e'] (P.next h) with
      | none => simp +decide only [Option.map_none, ↓reduceIte, hrP]; exact (number_nondigit _ (by decide) (by decide)).symm
      | some q' => exact absurd (by rw [hrP, lit_some _ _ _ hl]; rfl) (ht (rest q'))
    by_cases cf : c = 'f'
    · subst cf
      cases hl : lit ['a', 'l', 's', 'e'] (P.next h) with
      | none => simp +decide only [Option.map_none, ↓reduceIte, hrP]; exact (number_nondigit _ (by decide) (by decide)).symm
      | some q' => exact absurd (by rw [hrP, lit_some _ _ _ hl]; rfl) (hf (rest q'))
    by_cases cq : c = '"'
    · subst cq; exact absurd hrP (hq _)
    by_cases cb : c = '['
    · subst cb; exact absurd hrP (hb _)
    by_cases cbr : c = '{'
    · subst cbr; exact absurd hrP (hbr _)
    simp only [cn, ct, cf, cq, cb, cbr, if_false]
    exact number_rest P

theorem items_succ (n : Nat)
    (hv : ∀ p : s.Pos, (value n p).map (fun x => (x.1, rest x.2)) = Spec.Read.value n (rest p))
    (hi : ∀ p : s.Pos, (items n p).map (fun x => (x.1, rest x.2)) = Spec.Read.items n (rest p))
    (p : s.Pos) :
    (items (n + 1) p).map (fun x => (x.1, rest x.2)) = Spec.Read.items (n + 1) (rest p) := by
  simp only [items, Spec.Read.items]
  rw [← hv p]
  cases value n p with
  | none => rfl
  | some x =>
    obtain ⟨v, q⟩ := x
    simp only [Option.map_some, bind, Option.bind]
    rw [← skipWs_rest]
    by_cases h : skipWs q = s.endPos
    · simp [h, rest_end]
    · rw [rest_next _ h]; simp only [dif_neg h]
      by_cases c1 : (skipWs q).get h = ','
      · rw [c1]; simp only [↓reduceIte]
        rw [← hi]
        cases items n ((skipWs q).next h) <;> rfl
      · by_cases c2 : (skipWs q).get h = ']'
        · rw [c2]; simp +decide
        · simp only [c1, c2, if_false, Option.map_none]
          split
          · rename_i heq2; exact absurd (List.cons.inj heq2).1 c1
          · rename_i heq2; exact absurd (List.cons.inj heq2).1 c2
          · rfl

theorem members_succ (n : Nat)
    (hv : ∀ p : s.Pos, (value n p).map (fun x => (x.1, rest x.2)) = Spec.Read.value n (rest p))
    (hm : ∀ p : s.Pos, (members n p).map (fun x => (x.1, rest x.2)) = Spec.Read.members n (rest p))
    (p : s.Pos) :
    (members (n + 1) p).map (fun x => (x.1, rest x.2)) = Spec.Read.members (n + 1) (rest p) := by
  simp only [members, Spec.Read.members]
  rw [← skipWs_rest]
  generalize skipWs p = P
  by_cases h : P = s.endPos
  · simp [h, rest_end]
  rw [rest_next _ h]; simp only [dif_neg h]
  by_cases c1 : P.get h = '"'
  · rw [c1]; simp only [↓reduceIte, bind, Option.bind]
    have hk := str_rest s.length "" (P.next h)
    rw [← string_fuel (rest_length_le (P.next h))]
    cases hs : str s.length "" (P.next h) with
    | none =>
      rw [hs] at hk
      cases hs2 : Spec.Read.string s.length (rest (P.next h)) with
      | none => rfl
      | some y => rw [hs2] at hk; simp at hk
    | some x =>
      obtain ⟨k, q⟩ := x
      rw [hs] at hk
      cases hs2 : Spec.Read.string s.length (rest (P.next h)) with
      | none => rw [hs2] at hk; simp at hk
      | some y =>
        obtain ⟨k', r⟩ := y
        rw [hs2] at hk
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, String.toList_empty,
          List.nil_append] at hk
        obtain ⟨hk1, hk2⟩ := hk
        subst hk2
        have hk3 : Spec.strOf k' = k := by
          apply String.ext; rw [Spec.strOf_eq, String.toList_ofList, ← hk1]
        simp only [hk3]
        rw [← skipWs_rest]
        by_cases h2 : skipWs q = s.endPos
        · simp [h2, rest_end]
        rw [rest_next _ h2]; simp only [dif_neg h2]
        by_cases c2 : (skipWs q).get h2 = ':'
        · rw [c2]; simp only [↓reduceIte]
          rw [← hv]
          cases value n ((skipWs q).next h2) with
          | none => rfl
          | some z =>
            obtain ⟨v, r1⟩ := z
            simp only [Option.map_some]
            rw [← skipWs_rest]
            by_cases h3 : skipWs r1 = s.endPos
            · simp [h3, rest_end]
            rw [rest_next _ h3]; simp only [dif_neg h3]
            by_cases c3 : (skipWs r1).get h3 = ','
            · rw [c3]; simp only [↓reduceIte]
              rw [← hm]
              cases members n ((skipWs r1).next h3) <;> rfl
            · by_cases c4 : (skipWs r1).get h3 = '}'
              · rw [c4]; simp +decide
              · simp only [c3, c4, if_false, Option.map_none]
                split
                · rename_i heq2; exact absurd (List.cons.inj heq2).1 c3
                · rename_i heq2; exact absurd (List.cons.inj heq2).1 c4
                · rfl
        · simp only [c2, if_false, Option.map_none]
          split
          · rename_i heq2; exact absurd (List.cons.inj heq2).1 c2
          · rfl
  · simp only [c1, if_false, Option.map_none]
    split
    · rename_i heq2; exact absurd (List.cons.inj heq2).1 c1
    · rfl

theorem all_rest (n : Nat) :
    (∀ p : s.Pos, (value n p).map (fun x => (x.1, rest x.2)) = Spec.Read.value n (rest p)) ∧
    (∀ p : s.Pos, (items n p).map (fun x => (x.1, rest x.2)) = Spec.Read.items n (rest p)) ∧
    (∀ p : s.Pos, (members n p).map (fun x => (x.1, rest x.2)) = Spec.Read.members n (rest p)) := by
  induction n with
  | zero => exact ⟨fun _ => by simp [value, Spec.Read.value], fun _ => by simp [items, Spec.Read.items],
      fun _ => by simp [members, Spec.Read.members]⟩
  | succ n ih =>
    obtain ⟨hv, hi, hm⟩ := ih
    exact ⟨value_succ n hi hm, items_succ n hv hi, members_succ n hv hm⟩


/-! ## The reader as a loop -/

/-- An open container of the loop reader: an array whose `items` call gave its last value fuel
`m`, with the items read so far; or an object whose `members` call gave its last value fuel `m`,
with the members read so far and the key whose value is being read. -/
inductive Frame where
  | arr (m : Nat) (acc : Array Spec.Json)
  | obj (m : Nat) (acc : Array (String × Spec.Json)) (k : String)

/-- What the loop does next: read a value with fuel `n` at `p`, or hand the value `v` read up to
`q` to the innermost open container. -/
inductive Mode (s : String) where
  | val (n : Nat) (p : s.Pos)
  | ret (v : Spec.Json) (q : s.Pos)

def ofArr (acc : Array Spec.Json) (is : Spec.Json.Items) : Spec.Json.Items := acc.foldr Spec.Json.Items.cons is

def ofArrM (acc : Array (String × Spec.Json)) (ms : Spec.Json.Members) : Spec.Json.Members :=
  acc.foldr (fun x ms => Spec.Json.Members.cons x.1 x.2 ms) ms

theorem ofArr_push (acc : Array Spec.Json) (v : Spec.Json) (is : Spec.Json.Items) :
    ofArr (acc.push v) is = ofArr acc (.cons v is) := by
  simp [ofArr]

theorem ofArrM_push (acc : Array (String × Spec.Json)) (k : String) (v : Spec.Json) (ms : Spec.Json.Members) :
    ofArrM (acc.push (k, v)) ms = ofArrM acc (.cons k v ms) := by
  simp [ofArrM]

theorem ofArr_empty (is : Spec.Json.Items) : ofArr #[] is = is := rfl
theorem ofArrM_empty (ms : Spec.Json.Members) : ofArrM #[] ms = ms := rfl

/-- What `items (m + 1)` returns once its first value read returned `r`. -/
def itemsTail (m : Nat) : Option (Spec.Json × s.Pos) → Option (Spec.Json.Items × s.Pos)
  | none => none
  | some (v, q0) =>
    let q := skipWs q0
    if h : q = s.endPos then none
    else if q.get h = ',' then
      match items m (q.next h) with
      | none => none
      | some (is, r) => some (.cons v is, r)
    else if q.get h = ']' then some (.cons v .nil, q.next h)
    else none

theorem items_tail (m : Nat) (p : s.Pos) : items (m + 1) p = itemsTail m (value m p) := by
  rw [items]
  cases value m p with
  | none => rfl
  | some x => obtain ⟨v, q⟩ := x; rfl

/-- The key of a member and the position after its colon. -/
def memHead (p0 : s.Pos) : Option (String × s.Pos) :=
  let p := skipWs p0
  if h : p = s.endPos then none
  else if p.get h = '"' then
    match str s.length "" (p.next h) with
    | none => none
    | some (k, q0) =>
      let q := skipWs q0
      if h2 : q = s.endPos then none
      else if q.get h2 = ':' then some (k, q.next h2) else none
  else none

/-- What `members (m + 1)` returns once the value of its first member `k` returned `r`. -/
def membersTail (m : Nat) (k : String) : Option (Spec.Json × s.Pos) → Option (Spec.Json.Members × s.Pos)
  | none => none
  | some (v, r0) =>
    let r := skipWs r0
    if h3 : r = s.endPos then none
    else if r.get h3 = ',' then
      match members m (r.next h3) with
      | none => none
      | some (ms, r') => some (.cons k v ms, r')
    else if r.get h3 = '}' then some (.cons k v .nil, r.next h3)
    else none

theorem members_tail (m : Nat) (p : s.Pos) :
    members (m + 1) p = (match memHead p with
      | none => none
      | some (k, q) => membersTail m k (value m q)) := by
  rw [members, memHead]
  simp only
  split
  · rfl
  · split
    · split
      · rename_i h; simp [h]
      · rename_i k q h
        try simp only [h]
        split
        · rfl
        · split
          · rfl
          · rfl
    · rfl

/-- What the open containers `K` make of the value read `r` of their innermost one. -/
def after : List Frame → Option (Spec.Json × s.Pos) → Option (Spec.Json × s.Pos)
  | [], r => r
  | .arr m acc :: K, r => after K ((itemsTail m r).map fun x => (.arr (ofArr acc x.1), x.2))
  | .obj m acc k :: K, r => after K ((membersTail m k r).map fun x => (.obj (ofArrM acc x.1), x.2))

theorem after_none : ∀ K : List Frame, after K (none : Option (Spec.Json × s.Pos)) = none
  | [] => rfl
  | .arr _ _ :: K => after_none K
  | .obj _ _ _ :: K => after_none K

def Mode.sem : Mode s → Option (Spec.Json × s.Pos)
  | .val n p => value n p
  | .ret v q => some (v, q)

/-- The reader as a loop: the open containers are a list on the heap, one frame per nesting
level; an item or member read pushes onto its frame's Array. `F` bounds the number of steps; when
it runs out, the rest is read by the recursive reader (`after`), which a text of `F / 4` bytes
never reaches. -/
def loop : Nat → Mode s → List Frame → Option (Spec.Json × s.Pos)
  | 0, md, K => after K md.sem
  | _ + 1, .ret v q, [] => some (v, q)
  | F + 1, .ret v q0, .arr m acc :: K =>
    let q := skipWs q0
    if h : q = s.endPos then none
    else if q.get h = ',' then
      match m with
      | 0 => none
      | m' + 1 => loop F (.val m' (q.next h)) (.arr m' (acc.push v) :: K)
    else if q.get h = ']' then loop F (.ret (.arr (ofArr (acc.push v) .nil)) (q.next h)) K
    else none
  | F + 1, .ret v r0, .obj m acc k :: K =>
    let r := skipWs r0
    if h : r = s.endPos then none
    else if r.get h = ',' then
      match m with
      | 0 => none
      | m' + 1 =>
        match memHead (r.next h) with
        | none => none
        | some (k', q) => loop F (.val m' q) (.obj m' (acc.push (k, v)) k' :: K)
    else if r.get h = '}' then loop F (.ret (.obj (ofArrM (acc.push (k, v)) .nil)) (r.next h)) K
    else none
  | _ + 1, .val 0 _, _ => none
  | F + 1, .val (n + 1) p0, K =>
    let p := skipWs p0
    if h : p = s.endPos then none
    else
      let c := p.get h
      let q := p.next h
      if c = '[' then
        let q1 := skipWs q
        if h1 : q1 = s.endPos then
          match n with
          | 0 => none
          | n' + 1 => loop F (.val n' q) (.arr n' #[] :: K)
        else if q1.get h1 = ']' then loop F (.ret (.arr .nil) (q1.next h1)) K
        else match n with
          | 0 => none
          | n' + 1 => loop F (.val n' q) (.arr n' #[] :: K)
      else if c = '{' then
        let q1 := skipWs q
        if h1 : q1 = s.endPos then
          match n with
          | 0 => none
          | n' + 1 =>
            match memHead q with
            | none => none
            | some (k, q') => loop F (.val n' q') (.obj n' #[] k :: K)
        else if q1.get h1 = '}' then loop F (.ret (.obj .nil) (q1.next h1)) K
        else match n with
          | 0 => none
          | n' + 1 =>
            match memHead q with
            | none => none
            | some (k, q') => loop F (.val n' q') (.obj n' #[] k :: K)
      else
        match value (n + 1) p0 with
        | none => none
        | some (v, r) => loop F (.ret v r) K


theorem loop_ret_arr (F : Nat) (ih : ∀ (md : Mode s) (K : List Frame), loop F md K = after K md.sem)
    (v : Spec.Json) (q0 : s.Pos) (m : Nat) (acc : Array Spec.Json) (K : List Frame) :
    loop (F + 1) (.ret v q0) (.arr m acc :: K) = after (.arr m acc :: K) (some (v, q0)) := by
  simp only [loop, after, itemsTail]
  by_cases h : skipWs q0 = s.endPos
  · simp [h, after_none]
  · simp only [dif_neg h]
    by_cases c1 : (skipWs q0).get h = ','
    · simp only [c1, if_true]
      cases m with
      | zero => simp [items, after_none]
      | succ m' =>
        simp only
        rw [ih, Mode.sem, after, items_tail]
        cases itemsTail m' (value m' ((skipWs q0).next h)) with
        | none => simp [after_none]
        | some x => simp [ofArr_push]
    · by_cases c2 : (skipWs q0).get h = ']'
      · simp only [c1, c2, if_false, if_true]
        rw [ih, Mode.sem]; simp [after, ofArr_push]
      · simp [c1, c2, after_none]

theorem loop_ret_obj (F : Nat) (ih : ∀ (md : Mode s) (K : List Frame), loop F md K = after K md.sem)
    (v : Spec.Json) (r0 : s.Pos) (m : Nat) (acc : Array (String × Spec.Json)) (k : String) (K : List Frame) :
    loop (F + 1) (.ret v r0) (.obj m acc k :: K) = after (.obj m acc k :: K) (some (v, r0)) := by
  simp only [loop, after, membersTail]
  by_cases h : skipWs r0 = s.endPos
  · simp [h, after_none]
  · simp only [dif_neg h]
    by_cases c1 : (skipWs r0).get h = ','
    · simp only [c1, if_true]
      cases m with
      | zero => simp [members, after_none]
      | succ m' =>
        simp only
        rw [members_tail]
        cases memHead ((skipWs r0).next h) with
        | none => simp [after_none]
        | some x =>
          obtain ⟨k', q⟩ := x
          simp only
          rw [ih, Mode.sem, after]
          cases membersTail m' k' (value m' q) with
          | none => simp [after_none]
          | some x => simp [ofArrM_push]
    · by_cases c2 : (skipWs r0).get h = '}'
      · simp only [c1, c2, if_false, if_true]
        rw [ih, Mode.sem]; simp [after, ofArrM_push]
      · simp [c1, c2, after_none]

theorem loop_val (F : Nat) (ih : ∀ (md : Mode s) (K : List Frame), loop F md K = after K md.sem)
    (n : Nat) (p0 : s.Pos) (K : List Frame) :
    loop (F + 1) (.val (n + 1) p0) K = after K (value (n + 1) p0) := by
  by_cases h : skipWs p0 = s.endPos
  · simp only [loop, h, dite_true]
    rw [value]; simp [h, after_none]
  by_cases cb : (skipWs p0).get h = '['
  · simp only [loop, dif_neg h, cb, if_true]
    rw [value]; simp only [dif_neg h, cb]
    simp +decide only [↓reduceIte]
    split
    · cases n with
      | zero => simp [items, after_none]
      | succ n' => simp only; rw [ih, Mode.sem, after, items_tail]; rfl
    · split
      · rw [ih]; rfl
      · cases n with
        | zero => simp [items, after_none]
        | succ n' => simp only; rw [ih, Mode.sem, after, items_tail]; rfl
  by_cases cc : (skipWs p0).get h = '{'
  · simp only [loop, dif_neg h, cb, cc, if_true, if_false]
    rw [value]; simp only [dif_neg h, cc]
    simp +decide only [↓reduceIte]
    split
    · cases n with
      | zero => simp [members, after_none]
      | succ n' =>
        simp only; rw [members_tail]
        cases memHead ((skipWs p0).next h) with
        | none => simp [after_none]
        | some x => obtain ⟨k, q⟩ := x; simp only; rw [ih, Mode.sem, after]; rfl
    · split
      · rw [ih]; rfl
      · cases n with
        | zero => simp [members, after_none]
        | succ n' =>
          simp only; rw [members_tail]
          cases memHead ((skipWs p0).next h) with
          | none => simp [after_none]
          | some x => obtain ⟨k, q⟩ := x; simp only; rw [ih, Mode.sem, after]; rfl
  · simp only [loop, dif_neg h, cb, cc, if_false]
    cases hv : value (n + 1) p0 with
    | none => simp [after_none]
    | some x => obtain ⟨v, r⟩ := x; simp only; rw [ih]; rfl

theorem loop_eq : ∀ (F : Nat) (md : Mode s) (K : List Frame), loop F md K = after K md.sem
  | 0, md, K => by rw [loop]
  | F + 1, .ret v q, [] => by rw [loop]; rfl
  | F + 1, .ret v q, .arr m acc :: K => loop_ret_arr F (loop_eq F) v q m acc K
  | F + 1, .ret v q, .obj m acc k :: K => loop_ret_obj F (loop_eq F) v q m acc k K
  | F + 1, .val 0 p, K => by rw [loop, Mode.sem, value, after_none]
  | F + 1, .val (n + 1) p, K => loop_val F (loop_eq F) n p K

end P

end Text

/-- JSON text read into a value by the recursive position reader: what `readJson` is proved
against. -/
def readJsonRec (s : String) : Option Spec.Json :=
  match Text.P.value (2 * s.length + 2) s.startPos with
  | some (j, q) => if Text.P.skipWs q = s.endPos then some j else none
  | none => none

/-- JSON text read into a value, `none` when it is not one JSON value: the loop reader, its stack
depth independent of the number of items and of the nesting depth. -/
def readJson (s : String) : Option Spec.Json :=
  match Text.P.loop (4 * s.utf8ByteSize + 4) (.val (2 * s.length + 2) s.startPos) [] with
  | some (j, q) => if Text.P.skipWs q = s.endPos then some j else none
  | none => none

theorem readJson_rec (s : String) : readJson s = readJsonRec s := by
  simp only [readJson, readJsonRec, Text.P.loop_eq]; rfl

/-- A value printed as compact JSON text. -/
def showJson (j : Spec.Json) : String := Impl.Json.compactL j

theorem readJsonRec_eq (s : String) : readJsonRec s = Spec.readJson s := by
  have h := (Text.P.all_rest (s := s) (2 * s.length + 2)).1 s.startPos
  rw [Text.P.rest_start] at h
  simp only [readJsonRec, Spec.readJson, Spec.chars_eq, Spec.readChars, String.length_toList, ← h]
  cases Text.P.value (2 * s.length + 2) s.startPos with
  | none => rfl
  | some x =>
    obtain ⟨j, q⟩ := x
    simp only [Option.map_some, bind, Option.bind, ← Text.P.skipWs_rest, Text.P.rest_eq_nil]
    rfl

theorem readJson_eq (s : String) : readJson s = Spec.readJson s := by
  rw [readJson_rec, readJsonRec_eq]

theorem showJson_eq (j : Spec.Json) : showJson j = j.compact := Impl.Json.compactL_eq j

end Impl
