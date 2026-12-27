import Impl.Text
/-
Impl.Edge.Scan: an event's text searched and cut in one pass over its positions. The library's
`contains` and `splitOn` make objects for every character they look at, and every event of every
stream is read here.

Contract: `has_eq`, `holds_eq` (`String.contains`); `linesOf_text`, `eventsOf_text` (put together
again, the lines and the events of a text are the text).
-/
namespace Impl.Edge.Scan
open Impl.Text Impl.Text.P

variable {s : String}

/-- `c` and then `l` stand somewhere from `p` on. -/
def seek (c : Char) (l : List Char) (p : s.Pos) : Bool :=
  if h : p = s.endPos then false
  else if p.get h = c then (lit l (p.next h)).isSome || seek c l (p.next h)
  else seek c l (p.next h)
termination_by p
decreasing_by all_goals exact String.Pos.lt_next

theorem lit_iff (l : List Char) (p : s.Pos) : (lit l p).isSome = true ↔ l <+: rest p := by
  cases h : lit l p with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨r, hr⟩
    exact lit_none l p h r hr.symm
  | some q => simpa using ⟨rest q, (lit_some l p q h).symm⟩

theorem seek_iff (c : Char) (l : List Char) (p : s.Pos) : seek c l p = true ↔ (c :: l) <:+: rest p := by
  rw [seek]
  split
  · next h => subst h; simp [rest_end]
  · next h =>
    have ih := seek_iff c l (p.next h)
    rw [rest_next p h, List.infix_cons_iff, List.cons_prefix_cons]
    split
    · next hc => simp [hc, lit_iff, ih]
    · next hc => simp [ih, Ne.symm hc]
termination_by p
decreasing_by exact String.Pos.lt_next

/-- `text` has the characters `c` and `l`, one after another. -/
def has (c : Char) (l : List Char) (text : String) : Bool := seek c l text.startPos

theorem has_eq (c : Char) (l : List Char) (text : String) : has c l text = text.contains (String.ofList (c :: l)) := by
  rw [Bool.eq_iff_iff, has, seek_iff, rest_start, String.contains_string_iff, String.toList_ofList]

/-- `text` has the character `c`. -/
def holds (c : Char) (text : String) : Bool := has c [] text

theorem holds_eq (c : Char) (text : String) : holds c text = text.contains c := by
  rw [Bool.eq_iff_iff, holds, has, seek_iff, rest_start, String.contains_char_eq, decide_eq_true_iff]
  constructor
  · rintro ⟨a, b, h⟩; rw [← h]; simp
  · intro h; obtain ⟨a, b, h⟩ := List.append_of_mem h; exact ⟨a, b, by simp [h]⟩

/-! ## Cutting -/

/-- The lines from `b` on, the first of them read up to `p`, after those of `acc`. -/
def lines (b p : s.Pos) (acc : List String) : List String :=
  if h : p = s.endPos then (s.extract b p :: acc).reverse
  else if p.get h = '\n' then lines (p.next h) (p.next h) (s.extract b p :: acc)
  else lines b (p.next h) acc
termination_by p
decreasing_by all_goals exact String.Pos.lt_next

/-- What stands between the line feeds of a text. -/
def linesOf (text : String) : List String := lines text.startPos text.startPos []

/-- The events from `b` on, the first of them read up to `p`, after those of `acc`. `lf`: a line feed
stands before `p`, and no blank line has ended with it. -/
def events (b p : s.Pos) (lf : Bool) (acc : List String) : List String :=
  if h : p = s.endPos then (if b = p then acc else s.extract b p :: acc).reverse
  else if p.get h = '\n' then
    if lf then events (p.next h) (p.next h) false (s.extract b (p.next h) :: acc)
    else events b (p.next h) true acc
  else events b (p.next h) false acc
termination_by p
decreasing_by all_goals exact String.Pos.lt_next

/-- The events of a text, each with its blank line; the last may lack it. -/
def eventsOf (text : String) : List String := events text.startPos text.startPos false []

theorem rest_extract (b p : s.Pos) (h : b ≤ p) : rest b = (s.extract b p).toList ++ rest p := by
  simp only [rest, ← String.toList_append]
  congr 1
  rw [← String.toByteArray_inj]
  simp only [String.toByteArray_append, String.toByteArray_extract, String.Slice.toByteArray_copy]
  have h1 : b.offset.byteIdx ≤ p.offset.byteIdx := h
  simp [ByteArray.extract_append_extract, Nat.min_eq_left h1]

theorem next_le {b p : s.Pos} (h : b ≤ p) (hp : p ≠ s.endPos) : b ≤ p.next hp :=
  String.Pos.le_trans h (Std.le_of_lt String.Pos.lt_next)

theorem rest_ends (b : s.Pos) (h : b ≤ s.endPos) : rest b = (s.extract b s.endPos).toList := by
  rw [rest_extract b s.endPos h, rest_end, List.append_nil]

/-- A line with the line feed after it. -/
def fed (l : String) : List Char := l.toList ++ ['\n']

theorem lines_text (b p : s.Pos) (h : b ≤ p) (acc : List String) :
    (lines b p acc).flatMap fed = acc.reverse.flatMap fed ++ (rest b ++ ['\n']) := by
  rw [lines]
  split
  · next hp => subst hp; simp [fed, rest_ends b h]
  · next hp =>
    split
    · next hc =>
      rw [lines_text _ _ (String.Pos.le_refl _), rest_extract b p h, rest_next p hp, hc]; simp [fed]
    · rw [lines_text b _ (next_le h hp)]
termination_by p
decreasing_by all_goals exact String.Pos.lt_next

theorem linesOf_text (text : String) : (linesOf text).flatMap fed = text.toList ++ ['\n'] := by
  rw [linesOf, lines_text _ _ (String.Pos.le_refl _), rest_start]; rfl

theorem events_text (b p : s.Pos) (h : b ≤ p) (lf : Bool) (acc : List String) :
    (events b p lf acc).flatMap String.toList = acc.reverse.flatMap String.toList ++ rest b := by
  rw [events]
  split
  · next hp =>
    subst hp
    split
    · next hb => subst hb; simp [rest_end]
    · simp [rest_ends b h]
  · next hp =>
    split
    · split
      · rw [events_text _ _ (String.Pos.le_refl _), rest_extract b _ (next_le h hp)]; simp
      · rw [events_text b _ (next_le h hp)]
    · rw [events_text b _ (next_le h hp)]
termination_by p
decreasing_by all_goals exact String.Pos.lt_next

theorem eventsOf_text (text : String) : (eventsOf text).flatMap String.toList = text.toList := by
  rw [eventsOf, events_text _ _ (String.Pos.le_refl _), rest_start]; rfl

end Impl.Edge.Scan
