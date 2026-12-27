import Impl.Lines
import Impl.Mirror.Top
import Impl.Prim.Stream
/-
Impl.PrimI.Lines: `Impl.Lines.go` (the line-framed bytes of a feed, the unfinished line kept
reversed) as a loop: the deltas made so far are pushed onto an Array and the first failure kept, so
that a feed of any length runs in constant stack. The events are read by the copies (`itemR`,
`textR`), the bytes after the stream ended by `bytesR`.

`goB` reads a feed from its `ByteArray` by index (`goF`, a loop on the number of bytes left), not as
a `List UInt8`. The line being read is the carry the feed began with (`pre`) followed by the feed
from a start index (`s`) to the byte read (`i`): no cons per byte. A complete line is decoded from
`pre` and the feed directly (`textF`: `decL`, the UTF-8 decoding of `Utf8.goA` read by index); an
unfinished one is copied into the state's carry once, at the end of the feed. Whether the line is a
lone CR is a flag (`cr`). The setup is set once per feed: an item keeps the setup it was given
(`itemR_setup`). A line is read by `itemLine`, `itemR` of `.line` in which the string of a data
field is `String.ofList` (`strOf_eq`) and an event is parsed from its characters
(`chars (strOf cs) = cs`), not encoded and decoded again.

Then, each proved equal to the one before: `goG` reads a data line and the blank line after it
at once (`dataEvent`: the event parsed from the field's value itself, with no string made of it
and joined again; `goF_two`, `goG_eq`). `goH` makes an ASCII line a list once, from its last
character back, and hands its length to the JSON reader instead of counting it again (`textN`,
`dataValN`, `readCsN`; `goH_eq`). `goJ` passes over the bytes inside a line at once (`scan` finds
the next LF or CR; `goH_skip`, `goJ_eq`), and reads a line with no carry in front from the feed
directly (`textM`).

`itemLine` reads a unit as `itemR` does (Impl/Mirror/Stream.lean), and `dataEvent` and `dataEventN`
read an event that cannot fail (`safe`, Impl/Prim/StreamItem.lean) on the state itself, the six
fields `keep` restores read first: no state from before the event stays alive while the event
updates the part array, the open blocks and a growing text or arguments, so they are updated in
place. Any other event is read as `item` reads it.

Contract: `goR_eq : @goR = @go`; `goB_eq : goB m st b = goR m st st.carry.data.toList.reverse
b.data.toList`, from `goJ_eq`, `goH_eq`, `goG_eq` and `goF_eq` (reading from index `i` is `goA`
on `b.data.toList.drop i`), itself from `textF_eq` and `itemLine_eq : itemLine st l = itemR st
(.line l)`.
-/
namespace Impl.Lines
open Spec Spec.Stream

/-- `go` with the deltas so far (`acc`) and the first failure so far (`fl`). -/
def goA (m : Module) (st : St) (rc : List UInt8) (acc : Array Delta) (fl : Option Fail) :
    List UInt8 → St × List Delta × Option Fail
  | [] => ({ st with carry := ⟨rc.reverse.toArray⟩ }, acc.toList, fl)
  | b :: bs =>
    let st1 := { st with setup := coreSetup m, wire := coreWire st.wire }
    if st1.phase ≠ .streaming then
      let (st', ds, f) := Spec.Stream.bytesR m { st with carry := ⟨rc.reverse.toArray⟩ } (b :: bs)
      (st', acc.toList ++ ds, fl.or f)
    else
    let cur := if rc = [13] then [] else rc
    if b = 10 then
      if rc = [13] then goA m st1 [] acc fl bs
      else
        let (st, ds, f) := itemR { st1 with carry := ⟨[].toArray⟩ } (.line (textR cur.reverse))
        goA m st st.carry.data.toList.reverse (acc ++ ds.toArray) (fl.or f) bs
    else if b = 13 then
      let (st, ds, f) := itemR { st1 with carry := ⟨[13].toArray⟩ } (.line (textR cur.reverse))
      goA m st st.carry.data.toList.reverse (acc ++ ds.toArray) (fl.or f) bs
    else goA m st1 (b :: cur) acc fl bs

theorem goA_eq (m : Module) : ∀ (bs : List UInt8) (st : St) (rc : List UInt8) (acc : Array Delta)
    (fl : Option Fail),
    goA m st rc acc fl bs = ((go m st rc bs).1, acc.toList ++ (go m st rc bs).2.1, fl.or (go m st rc bs).2.2)
  | [], st, rc, acc, fl => by simp [goA, go]
  | b :: bs, st, rc, acc, fl => by
    rw [goA, go]
    simp only [Spec.Stream.bytesR_eq, Spec.Stream.itemR_eq, Spec.Stream.textR_eq]
    by_cases hp : ({ st with setup := coreSetup m, wire := coreWire st.wire } : St).phase ≠ .streaming
    · rw [if_pos hp, if_pos hp]
    · rw [if_neg hp, if_neg hp]
      by_cases h10 : b = 10
      · rw [if_pos h10, if_pos h10]
        by_cases h13 : rc = [13]
        · rw [if_pos h13, if_pos h13, goA_eq m bs]
          simp
        · simp only [h13, ite_false, if_false]
          rw [goA_eq m bs]
          simp [Option.or_assoc]
      · rw [if_neg h10, if_neg h10]
        by_cases h13 : b = 13
        · rw [if_pos h13, if_pos h13, goA_eq m bs]
          simp [Option.or_assoc]
        · rw [if_neg h13, if_neg h13, goA_eq m bs]
          simp

/-- `go` as a loop. -/
def goR (m : Module) (st : St) (rc : List UInt8) (bs : List UInt8) : St × List Delta × Option Fail :=
  goA m st rc #[] none bs

theorem goR_eq : @goR = @go := by
  funext m st rc bs
  rw [goR, goA_eq]
  simp

/-! ## A feed read by index -/

theorem len_data (b : ByteArray) : b.data.toList.length = b.size := by
  rw [Array.length_toList, ByteArray.size_data]

theorem drop_get (b : ByteArray) (i : Nat) (h : i < b.size) :
    b.data.toList.drop i = b.get! i :: b.data.toList.drop (i + 1) := by
  have hl : i < b.data.toList.length := by rw [len_data]; exact h
  rw [List.drop_eq_getElem_cons hl]
  congr 1
  cases b with
  | mk d =>
    have hd : i < d.size := by rw [← Array.length_toList]; exact hl
    show d.toList[i] = d[i]!
    rw [getElem!_pos d i hd, Array.getElem_toList]

theorem get_eq (b : ByteArray) (i : Nat) (h : i < b.data.toList.length) : b.data.toList[i] = b.get! i := by
  have h2 := drop_get b i (by rw [len_data] at h; exact h)
  rw [List.drop_eq_getElem_cons h] at h2
  exact (List.cons.inj h2).1

theorem take_one_more (l : List UInt8) (lo hi : Nat) (h1 : lo ≤ hi) (h2 : hi < l.length) :
    (l.drop lo).take (hi + 1 - lo) = (l.drop lo).take (hi - lo) ++ [l[hi]] := by
  rw [show hi + 1 - lo = (hi - lo) + 1 by omega, List.take_add_one]
  congr 1
  rw [List.getElem?_drop, show lo + (hi - lo) = hi by omega, List.getElem?_eq_getElem h2]
  rfl

/-- Showing deltas keeps the setup. -/
theorem note_setup : ∀ (ds : List Delta) (st : St), (note st ds).1.setup = st.setup
  | [], st => rfl
  | d :: ds, st => by
    simp only [note]
    split
    · rw [note_setup ds]
      cases d <;> rfl
    · exact note_setup ds st

/-- An item keeps the setup it was given. -/
theorem item_setup (st : St) (it : Item) : (item st it).1.setup = st.setup := by
  unfold item
  split
  · rfl
  · rfl
  · split
    · rfl
    · exact note_setup _ _

theorem itemR_setup (st : St) (it : Item) : (itemR st it).1.setup = st.setup := by
  rw [itemR_eq]; exact item_setup st it

/-- Showing deltas keeps the wire. -/
theorem note_wire : ∀ (ds : List Delta) (st : St), (note st ds).1.wire = st.wire
  | [], st => rfl
  | d :: ds, st => by
    simp only [note]
    split
    · rw [note_wire ds]
      cases d <;> rfl
    · exact note_wire ds st

/-- An item keeps the wire it was given. -/
theorem item_wire (st : St) (it : Item) : (item st it).1.wire = st.wire := by
  unfold item
  split
  · rfl
  · rfl
  · split
    · rfl
    · exact note_wire _ _

theorem itemR_core (m : Module) (st : St) (it : Item) (h : st.setup = coreSetup m ∧ coreWire st.wire = st.wire) :
    (itemR st it).1.setup = coreSetup m ∧ coreWire (itemR st it).1.wire = (itemR st it).1.wire := by
  rw [itemR_eq, item_setup, item_wire]; exact h

theorem setup_same (st : St) (x : StreamSetup) (h : st.setup = x) : { st with setup := x } = st := by
  cases st; subst h; rfl

theorem coreWire_idem (w : WireState) : coreWire (coreWire w) = coreWire w := by
  cases w <;> rfl

theorem core_same (m : Module) (st : St) (h : st.setup = coreSetup m ∧ coreWire st.wire = st.wire) :
    { st with setup := coreSetup m, wire := coreWire st.wire } = st := by
  cases st; simp only at h; obtain ⟨h1, h2⟩ := h; subst h1; rw [h2]

/-- The bytes after the stream ended set the setup and nothing else. -/
theorem bytes_stopped (m : Module) : ∀ (l : List UInt8) (st : St) (x : UInt8), st.phase ≠ .streaming →
    Spec.Stream.bytes m st (x :: l) = ({ st with setup := coreSetup m, wire := coreWire st.wire }, [], none)
  | [], st, x, h => by
    simp [Spec.Stream.bytes, Spec.Stream.byte, h, coreWire_idem]
  | y :: l, st, x, h => by
    rw [Spec.Stream.bytes]
    have h1 : Spec.Stream.byte m st x = ({ st with setup := coreSetup m, wire := coreWire st.wire }, [], none) := by
      simp [Spec.Stream.byte, h]
    rw [h1]
    simp only []
    rw [bytes_stopped m l { st with setup := coreSetup m, wire := coreWire st.wire } y h]
    simp [coreWire_idem]

theorem byte_setup (m : Module) (a : St) (x : UInt8) :
    Spec.Stream.byte m a x = Spec.Stream.byte m { a with setup := coreSetup m, wire := coreWire a.wire } x := by
  cases a with
  | mk setup carry lines parts blocks held think toolCalls started usage stop refusal finished phase wire =>
    cases wire <;> rfl

theorem bytes_setup (m : Module) (a : St) (x : UInt8) (rest : List UInt8) :
    Spec.Stream.bytes m a (x :: rest) = Spec.Stream.bytes m { a with setup := coreSetup m, wire := coreWire a.wire } (x :: rest) := by
  rw [Spec.Stream.bytes, Spec.Stream.bytes, byte_setup m a x]

theorem bytes_congr (m : Module) (a b : St) (x : UInt8) (rest : List UInt8)
    (h : ({ a with setup := coreSetup m, wire := coreWire a.wire } : St) = { b with setup := coreSetup m, wire := coreWire b.wire }) :
    Spec.Stream.bytes m a (x :: rest) = Spec.Stream.bytes m b (x :: rest) := by
  rw [bytes_setup m a, bytes_setup m b, h]

/-- `goA` on bytes reads the state with its setup set. -/
theorem goA_setup (m : Module) (st : St) (rc : List UInt8) (acc : Array Delta) (fl : Option Fail)
    (x : UInt8) (rest : List UInt8) :
    goA m st rc acc fl (x :: rest) = goA m { st with setup := coreSetup m, wire := coreWire st.wire } rc acc fl (x :: rest) := by
  have hb : Spec.Stream.bytesR m { st with carry := ⟨rc.reverse.toArray⟩ } (x :: rest)
      = Spec.Stream.bytesR m { { st with setup := coreSetup m, wire := coreWire st.wire } with carry := ⟨rc.reverse.toArray⟩ } (x :: rest) := by
    rw [Spec.Stream.bytesR_eq]; exact bytes_congr m _ _ x rest (by simp [coreWire_idem])
  rw [goA, goA, hb]
  clear hb
  cases st with
  | mk setup carry lines parts blocks held think toolCalls started usage stop refusal finished phase wire =>
    cases wire <;> rfl

theorem carry_eq (b pre : ByteArray) (s i : Nat) :
    pre ++ b.extract s i = ⟨(pre.data.toList ++ (b.data.toList.drop s).take (i - s)).toArray⟩ := by
  cases hp : pre ++ b.extract s i with
  | mk d =>
    have hd : d = pre.data ++ b.data.extract s i := by
      have := congrArg ByteArray.data hp
      rw [ByteArray.data_append, ByteArray.data_extract] at this
      exact this.symm
    subst hd
    congr 1
    apply Array.toList_inj.mp
    simp [Array.toList_append, Array.toList_extract]

/-- Whether a carry is a lone CR. -/
def isCR (c : ByteArray) : Bool := c.size == 1 && c.get! 0 == 13

theorem isCR_eq (c : ByteArray) : isCR c = decide (c.data.toList.reverse = [13]) := by
  simp only [rev13]
  unfold isCR
  by_cases h : c.size = 1
  · have hd := drop_get c 0 (by omega)
    simp only [List.drop_zero] at hd
    have h1 : c.data.toList.drop 1 = [] := List.drop_eq_nil_of_le (by rw [len_data]; omega)
    rw [h1] at hd
    rw [hd]; simp only [h, beq_self_eq_true, Bool.true_and, List.cons.injEq, and_true]
    by_cases hx : c.get! 0 = 13 <;> simp [hx]
  · have : c.data.toList ≠ [13] := by
      intro e; have := congrArg List.length e; rw [len_data] at this; simp at this; omega
    simp [h, this]

/-- `Lenient.readJsonR (strOf cs)`: the characters parsed as they are (`chars (strOf cs) = cs`). -/
def readCs (cs : List Char) : Option Json :=
  match Spec.Stream.Lenient.run [] (.val (cs.length + 1) cs) with
  | some (j, r) => if Spec.Stream.Lenient.skipWs r = [] then some j else none
  | none => none

theorem readCs_eq (cs : List Char) : readCs cs = Spec.Stream.Lenient.readJsonR (strOf cs) := by
  rw [Spec.Stream.Lenient.readJsonR_apply, ← Spec.Stream.Lenient.readJsonM_eq]
  unfold readCs Spec.Stream.Lenient.readJsonM
  simp only [Spec.charsR_eq, Spec.chars_strOf]
  rfl

/-- `unitR st (.line l)`, with `String.ofList` for `strOf` (`strOf_eq`) and an event parsed from
its characters, not from their string (`readCs_eq`). -/
def unitLine (st : St) (l : List Char) : Except Fail (St × Option Json) :=
  match framing st.setup.profile.module with
  | .ndjson =>
    if l = [] then .ok (st, none) else
    match readCs l with
    | some j => .ok (st, some j)
    | none => .error (.malformed "an NDJSON line that is not JSON")
  | _ =>
    if l = [] then
      if st.lines = [] then .ok (st, none) else
      let d := charsR ("\n".intercalate st.lines)
      if d = "[DONE]".toList then .ok ({ st with lines := [] }, some (.str "[DONE]")) else
      match readCs d with
      | some j => .ok ({ st with lines := [] }, some j)
      | none => .error (.malformed "stream event that is not JSON")
    else
      let (name, rest) := l.span (fun c => c != ':')
      let v := match rest with
        | ':' :: ' ' :: v => v
        | ':' :: v => v
        | _ => []
      if name = "data".toList then .ok ({ st with lines := st.lines ++ [String.ofList v] }, none)
      else .ok (st, none)

theorem unitLine_eq (st : St) (l : List Char) : unitLine st l = unitR st (.line l) := by
  unfold unitLine unitR
  simp only [readCs_eq, Spec.strOf_eq]
  rfl

/-- `itemR st (.line l)`, through `unitLine`: as `itemR`, an event that cannot fail (`safe`) is read
with the state before the unit let go, the six fields `keep` restores read first. -/
def itemLine (st : St) (l : List Char) : St × List Delta × Option Fail :=
  match unitLine st l with
  | .error f => ({ st with phase := .failed }, [], some f)
  | .ok (s, none) => (keep st s, [], none)
  | .ok (s, some e) =>
    if safe s e then
      let setup := st.setup
      let started := st.started
      let phase := st.phase
      let wire := st.wire
      let calls := st.calls
      let forwarded := st.forwarded
      match eventR s e with
      | .error f =>
        let z := Spec.Stream.start setup.profile.module
        ({ z with setup := setup, started := started, phase := phase, wire := wire, calls := calls,
                  forwarded := forwarded }, [], some f)
      | .ok (s, ds) =>
        let (s, ds) := noteR { s with setup := setup, started := started, phase := phase, wire := wire,
                                      calls := calls, forwarded := forwarded } ds
        (s, ds, none)
    else
      match eventR s e with
      | .error f => ({ st with phase := .failed }, [], some (checkInBand Spec.readJsonR st.lines f))
      | .ok (s, ds) => let (s, ds) := noteR (keep st s) ds; (s, ds, none)

theorem itemLine_eq (st : St) (l : List Char) : itemLine st l = itemR st (.line l) := by
  unfold itemLine itemR
  rw [unitLine_eq]
  rfl

/-- The line being read, `pre` followed by `b[s..i)`, as a list. -/
def lineList (b pre : ByteArray) (s i : Nat) : List UInt8 :=
  pre.data.toList ++ (b.data.toList.drop s).take (i - s)

/-- Byte `j` of the line `pre` followed by `b[s..)`. -/
def byteAt (b pre : ByteArray) (s j : Nat) : UInt8 :=
  if j < pre.size then pre.get! j else b.get! (s + (j - pre.size))

theorem lineList_length (b pre : ByteArray) (s i : Nat) (hi : i ≤ b.size) :
    (lineList b pre s i).length = pre.size + (i - s) := by
  simp only [lineList, List.length_append, List.length_take, List.length_drop, len_data]
  omega

theorem lineList_get (b pre : ByteArray) (s i j : Nat) (h : j < (lineList b pre s i).length) :
    (lineList b pre s i)[j] = byteAt b pre s j := by
  unfold byteAt
  simp only [lineList] at h ⊢
  rw [List.getElem_append]
  split
  · rename_i hj
    rw [get_eq pre j hj, if_pos (by rw [len_data] at hj; exact hj)]
  · rename_i hj
    rw [if_neg (by rw [len_data] at hj; exact hj)]
    rw [List.getElem_take, List.getElem_drop]
    have hb : s + (j - pre.data.toList.length) < b.data.toList.length := by
      simp only [List.length_append, List.length_take, List.length_drop] at h
      omega
    rw [get_eq b _ hb, len_data]

theorem lineList_drop (b pre : ByteArray) (s i j : Nat) (h : j < (lineList b pre s i).length) :
    (lineList b pre s i).drop j = byteAt b pre s j :: (lineList b pre s i).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons h, lineList_get b pre s i j h]

/-- UTF-8 decoding of `k` bytes of the line from its byte `j` (`byteAt`): `Utf8.goA`, read by
index. -/
def decL (b pre : ByteArray) (s : Nat) : Nat → Nat → Array Char → Nat → Nat → Array Char
  | 0, _, out, _, _ => out
  | k + 1, j, out, acc, need =>
    let x := (byteAt b pre s j).toNat
    match need with
    | 0 =>
      if x < 0x80 then decL b pre s k (j + 1) (out.push (Char.ofNat x)) 0 0
      else if x < 0xE0 then decL b pre s k (j + 1) out (x % 32) 1
      else if x < 0xF0 then decL b pre s k (j + 1) out (x % 16) 2
      else decL b pre s k (j + 1) out (x % 8) 3
    | n + 1 =>
      if n = 0 then decL b pre s k (j + 1) (out.push (Char.ofNat (acc * 64 + x % 64))) 0 0
      else decL b pre s k (j + 1) out (acc * 64 + x % 64) n

theorem decL_eq (b pre : ByteArray) (s i : Nat) : ∀ (k j : Nat) (out : Array Char) (acc need : Nat),
    j + k = (lineList b pre s i).length →
    decL b pre s k j out acc need = Utf8.goA out (((lineList b pre s i).drop j).map UInt8.toNat) acc need
  | 0, j, out, acc, need, h => by
    rw [List.drop_eq_nil_of_le (by omega)]
    simp [decL, Utf8.goA]
  | k + 1, j, out, acc, need, h => by
    rw [lineList_drop b pre s i j (by omega), List.map_cons]
    cases need with
    | zero =>
      simp only [decL, Utf8.goA]
      split
      · rw [decL_eq b pre s i k (j + 1) _ _ _ (by omega)]
      · split
        · rw [decL_eq b pre s i k (j + 1) _ _ _ (by omega)]
        · split
          · rw [decL_eq b pre s i k (j + 1) _ _ _ (by omega)]
          · rw [decL_eq b pre s i k (j + 1) _ _ _ (by omega)]
    | succ n =>
      simp only [decL, Utf8.goA]
      split
      · rw [decL_eq b pre s i k (j + 1) _ _ _ (by omega)]
      · rw [decL_eq b pre s i k (j + 1) _ _ _ (by omega)]

/-- The characters of the line being read (`textR` of `lineList`, `textF_eq`), decoded from `pre`
and the feed directly. -/
def textF (b pre : ByteArray) (s i : Nat) : List Char :=
  (decL b pre s (pre.size + (i - s)) 0 #[] 0 0).toList

/-- The bytes of feed `b` from index `i` on, `n` of them left: as `goA` with the carry reversed,
the line being read is `pre` followed by `b[s..i)`, and `cr` says whether it is a lone CR. The
state's setup is the core one (set once, before the first byte). -/
def goF (m : Module) (b : ByteArray) : Nat → St → ByteArray → Nat → Bool → Nat → Array Delta →
    Option Fail → St × List Delta × Option Fail
  | 0, st, pre, s, _, i, acc, fl => ({ st with carry := pre ++ b.extract s i }, acc.toList, fl)
  | n + 1, st, pre, s, cr, i, acc, fl =>
    match st.phase with
    | .streaming =>
      let x := b.get! i
      if x = 10 then
        if cr then goF m b n st ByteArray.empty (i + 1) false (i + 1) acc fl
        else
          let (st, ds, f) := itemLine { st with carry := ⟨[].toArray⟩ } (textF b pre s i)
          goF m b n st st.carry (i + 1) (isCR st.carry) (i + 1) (acc ++ ds.toArray) (fl.or f)
      else if x = 13 then
        let (st, ds, f) := itemLine { st with carry := ⟨[13].toArray⟩ } (if cr then [] else textF b pre s i)
        goF m b n st st.carry (i + 1) (isCR st.carry) (i + 1) (acc ++ ds.toArray) (fl.or f)
      else if cr then goF m b n st ByteArray.empty i false (i + 1) acc fl
      else goF m b n st pre s false (i + 1) acc fl
    | _ => ({ st with carry := pre ++ b.extract s i }, acc.toList, fl)

/-- The reversed carry `goA` has where `goF` has `pre`, `s` and `i`. -/
def rcOf (b pre : ByteArray) (s i : Nat) : List UInt8 :=
  (pre.data.toList ++ (b.data.toList.drop s).take (i - s)).reverse

theorem textF_eq (b pre : ByteArray) (s i : Nat) (hi : i ≤ b.size) :
    textF b pre s i = textR (rcOf b pre s i).reverse := by
  rw [textF, decL_eq b pre s i _ 0 #[] 0 0 (by rw [lineList_length b pre s i hi]; omega), rcOf,
    List.reverse_reverse, List.drop_zero, Spec.Stream.textR, Utf8.goR]
  rfl

theorem rc_succ (b pre : ByteArray) (s i : Nat) (hs : s ≤ i) (hi : i < b.size) :
    rcOf b pre s (i + 1) = b.get! i :: rcOf b pre s i := by
  have hl : i < b.data.toList.length := by rw [len_data]; exact hi
  rw [rcOf, rcOf, take_one_more _ s i hs hl, get_eq b i hl]
  simp

theorem rc_empty (b : ByteArray) (i : Nat) (hi : i < b.size) :
    rcOf b ByteArray.empty i (i + 1) = [b.get! i] := by
  have := rc_succ b ByteArray.empty i i (Nat.le_refl _) hi
  rw [this]
  simp [rcOf, ByteArray.data_empty]

theorem rc_at (b c : ByteArray) (i : Nat) : rcOf b c i i = c.data.toList.reverse := by
  simp [rcOf]

/-- Reading from index `i` is `goA` on the bytes from `i` on. -/
theorem goF_eq (m : Module) (b : ByteArray) : ∀ (n : Nat) (st : St) (pre : ByteArray) (s : Nat) (cr : Bool)
    (i : Nat) (acc : Array Delta) (fl : Option Fail),
    i + n = b.size → s ≤ i → (st.setup = coreSetup m ∧ coreWire st.wire = st.wire) → cr = decide (rcOf b pre s i = [13]) →
    goF m b n st pre s cr i acc fl = goA m st (rcOf b pre s i) acc fl (b.data.toList.drop i)
  | 0, st, pre, s, cr, i, acc, fl, hn, hs, hsu, hcr => by
    have : b.data.toList.drop i = [] := List.drop_eq_nil_of_le (by rw [len_data]; omega)
    rw [this, goF, goA]
    simp only [rcOf, List.reverse_reverse]
    rw [carry_eq]
  | n + 1, st, pre, s, cr, i, acc, fl, hn, hs, hsu, hcr => by
    have hi : i < b.size := by omega
    have h1 : ({ st with setup := coreSetup m, wire := coreWire st.wire } : St) = st := core_same m st hsu
    have hl : textF b pre s i = textR (rcOf b pre s i).reverse := textF_eq b pre s i (by omega)
    have step : ∀ (st' : St) (acc' : Array Delta) (fl' : Option Fail), (st'.setup = coreSetup m ∧ coreWire st'.wire = st'.wire) →
        goF m b n st' st'.carry (i + 1) (isCR st'.carry) (i + 1) acc' fl'
          = goA m st' st'.carry.data.toList.reverse acc' fl' (b.data.toList.drop (i + 1)) := by
      intro st' acc' fl' h'
      rw [goF_eq m b n st' st'.carry (i + 1) (isCR st'.carry) (i + 1) acc' fl' (by omega) (by omega) h'
        (by rw [isCR_eq, rc_at]), rc_at]
    rw [drop_get b i hi, goA, goF]
    simp only [h1, itemLine_eq]
    generalize hrc : rcOf b pre s i = rc at hcr hl
    cases hp : st.phase with
    | streaming =>
      simp only [ne_eq, not_true_eq_false, ite_false]
      by_cases h10 : b.get! i = 10
      · rw [if_pos h10, if_pos h10]
        by_cases hc : rc = [13]
        · have hcr' : cr = true := by simp [hcr, hc]
          rw [if_pos hcr', if_pos hc]
          rw [goF_eq m b n st ByteArray.empty (i + 1) false (i + 1) acc fl (by omega) (by omega) hsu
            (by simp [rc_at, ByteArray.data_empty]), rc_at]
          simp [ByteArray.data_empty]
        · have hcr' : ¬ cr = true := by simp [hcr, hc]
          rw [if_neg hcr', if_neg hc]
          simp only [hc, ite_false, hl, hsu]
          rw [step]
          exact itemR_core m _ _ ⟨rfl, hsu.2⟩
      · rw [if_neg h10, if_neg h10]
        by_cases h13 : b.get! i = 13
        · rw [if_pos h13, if_pos h13]
          have ht : (if cr = true then [] else textF b pre s i) = textR (if rc = [13] then [] else rc).reverse := by
            by_cases hc : rc = [13]
            · simp [hcr, hc]; rfl
            · simp [hcr, hc, hl]
          rw [ht]
          simp only [hsu]
          rw [step]
          exact itemR_core m _ _ ⟨rfl, hsu.2⟩
        · rw [if_neg h13, if_neg h13]
          by_cases hc : rc = [13]
          · have hcr' : cr = true := by simp [hcr, hc]
            rw [if_pos hcr', if_pos hc]
            rw [goF_eq m b n st ByteArray.empty i false (i + 1) acc fl (by omega) (by omega) hsu
              (by rw [rc_empty b i hi]; simp [h13]), rc_empty b i hi]
          · have hcr' : ¬ cr = true := by simp [hcr, hc]
            rw [if_neg hcr', if_neg hc]
            rw [goF_eq m b n st pre s false (i + 1) acc fl (by omega) (by omega) hsu
              (by rw [rc_succ b pre s i hs hi, hrc]; simp [h13]), rc_succ b pre s i hs hi, hrc]
    | _ =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, ite_true]
      rw [Spec.Stream.bytesR_eq, bytes_stopped]
      · simp only [List.append_nil, Option.or_none, hsu]
        rw [carry_eq, ← hrc, rcOf, List.reverse_reverse]
      · exact nofun

/-! ## A data line and the blank line after it, read at once -/
/-- The value of a data field: `some v` when `l` is the line `data:v` or `data: v` (`unitLine`
adds `String.ofList v` to the event's data lines). -/
def dataVal (l : List Char) : Option (List Char) :=
  if l = [] then none else
  let (name, rest) := l.span (fun c => c != ':')
  if name = "data".toList then
    some (match rest with
      | ':' :: ' ' :: v => v
      | ':' :: v => v
      | _ => [])
  else none

/-- A data line with value `v` then a blank line, on a state with no data line yet (`itemLine`
twice, `itemLine_blank`): the event read from `v` itself, no string made of it but on failure. An
event that cannot fail (`safe`) is read on the state itself, the six fields `keep` restores read
first, so that nothing keeps the state alive while the event updates it. -/
def dataEvent (st : St) (v : List Char) : St × List Delta × Option Fail :=
  match (if v = "[DONE]".toList then some (Json.str "[DONE]") else readCs v) with
  | none => ({ st with lines := [String.ofList v], phase := .failed }, [], some (.malformed "stream event that is not JSON"))
  | some e =>
    if safe st e then
      let setup := st.setup
      let started := st.started
      let phase := st.phase
      let wire := st.wire
      let calls := st.calls
      let forwarded := st.forwarded
      match eventR st e with
      | .error f =>
        let z := Spec.Stream.start setup.profile.module
        ({ z with setup := setup, started := started, phase := phase, wire := wire, calls := calls,
                  forwarded := forwarded }, [], some f)
      | .ok (s, ds) =>
        let (s, ds) := noteR { s with setup := setup, started := started, phase := phase, wire := wire,
                                      calls := calls, forwarded := forwarded } ds
        (s, ds, none)
    else
      match eventR st e with
      | .error f =>
        let lines := [String.ofList v]
        ({ st with lines, phase := .failed }, [], some (checkInBand Spec.readJsonR lines f))
      | .ok (s, ds) => let (s, ds) := noteR (keep st s) ds; (s, ds, none)

theorem keep_lines (st : St) (x : List String) : keep st { st with lines := x } = { st with lines := x } := by
  cases st; rfl

theorem unitLine_data (st : St) (l v : List Char) (hf : framing st.setup.profile.module ≠ .ndjson)
    (hv : dataVal l = some v) : unitLine st l = .ok ({ st with lines := st.lines ++ [String.ofList v] }, none) := by
  unfold dataVal at hv
  have hl : l ≠ [] := by intro h; rw [if_pos h] at hv; cases hv
  rw [if_neg hl] at hv
  unfold unitLine
  cases hs : l.span (fun c => c != ':') with
  | mk name rest =>
    rw [hs] at hv
    simp only at hv
    split at hv
    · rename_i hn
      cases hfr : framing st.setup.profile.module with
      | ndjson => exact absurd hfr hf
      | sse =>
        simp only [if_neg hl, hn, if_true]
        cases (Option.some.inj hv); rfl
      | frames =>
        simp only [if_neg hl, hn, if_true]
        cases (Option.some.inj hv); rfl
    · cases hv

theorem itemLine_data (st : St) (l v : List Char) (hf : framing st.setup.profile.module ≠ .ndjson)
    (hv : dataVal l = some v) : itemLine st l = ({ st with lines := st.lines ++ [String.ofList v] }, [], none) := by
  unfold itemLine
  rw [unitLine_data st l v hf hv]
  simp only [keep_lines]

theorem chars_ofList (v : List Char) : charsR ("\n".intercalate [String.ofList v]) = v := by
  have h1 : "\n".intercalate [String.ofList v] = String.ofList v := rfl
  rw [h1, Spec.charsR_eq, ← Spec.strOf_eq, Spec.chars_strOf]

theorem itemLine_blank (st : St) (v : List Char) (hf : framing st.setup.profile.module ≠ .ndjson)
    (h0 : st.lines = []) : itemLine { st with lines := [String.ofList v] } [] = dataEvent st v := by
  have hst : ({ { st with lines := [String.ofList v] } with lines := [] } : St) = st := by
    cases st; simp only at h0; subst h0; rfl
  unfold itemLine unitLine dataEvent
  cases hfr : framing st.setup.profile.module with
  | ndjson => exact absurd hfr hf
  | sse =>
    simp only [if_true, chars_ofList, hst]
    by_cases hd : v = "[DONE]".toList
    · simp only [hd, if_true]
      rfl
    · simp only [hd, if_false]
      cases readCs v <;> rfl
  | frames =>
    simp only [if_true, chars_ofList, hst]
    by_cases hd : v = "[DONE]".toList
    · simp only [hd, if_true]
      rfl
    · simp only [hd, if_false]
      cases readCs v <;> rfl


/-- When the line just ended at index `i` (by LF) is a data line with value `v`, the next byte an
LF (a blank line: the event ends), on a state with no data line yet and a module that is not
NDJSON: `some v`. -/
def fuseOf (b : ByteArray) (i : Nat) (st : St) (l : List Char) : Option (List Char) :=
  match framing st.setup.profile.module with
  | .ndjson => none
  | _ => if st.lines.isEmpty && b.get! (i + 1) == 10 then dataVal l else none

theorem fuseOf_some (b : ByteArray) (i : Nat) (st : St) (l v : List Char) (h : fuseOf b i st l = some v) :
    framing st.setup.profile.module ≠ .ndjson ∧ st.lines = [] ∧ b.get! (i + 1) = 10 ∧ dataVal l = some v := by
  unfold fuseOf at h
  cases hfr : framing st.setup.profile.module with
  | ndjson => rw [hfr] at h; cases h
  | sse =>
    rw [hfr] at h
    simp only at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
      exact ⟨nofun, hc.1, hc.2, h⟩
    · cases h
  | frames =>
    rw [hfr] at h
    simp only at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
      exact ⟨nofun, hc.1, hc.2, h⟩
    · cases h

/-- `goF` with a data line and the blank line after it read at once (`dataEvent`). -/
def goG (m : Module) (b : ByteArray) : Nat → St → ByteArray → Nat → Bool → Nat → Array Delta →
    Option Fail → St × List Delta × Option Fail
  | 0, st, pre, s, _, i, acc, fl => ({ st with carry := pre ++ b.extract s i }, acc.toList, fl)
  | n + 1, st, pre, s, cr, i, acc, fl =>
    match st.phase with
    | .streaming =>
      let x := b.get! i
      if x = 10 then
        if cr then goG m b n st ByteArray.empty (i + 1) false (i + 1) acc fl
        else
          let l := textF b pre s i
          match n with
          | 0 =>
            let (st, ds, f) := itemLine { st with carry := ⟨[].toArray⟩ } l
            goG m b 0 st st.carry (i + 1) (isCR st.carry) (i + 1) (acc ++ ds.toArray) (fl.or f)
          | n' + 1 =>
            match fuseOf b i st l with
            | some v =>
              let (st, ds, f) := dataEvent { st with carry := ⟨[].toArray⟩ } v
              goG m b n' st st.carry (i + 2) (isCR st.carry) (i + 2) (acc ++ ds.toArray) (fl.or f)
            | none =>
              let (st, ds, f) := itemLine { st with carry := ⟨[].toArray⟩ } l
              goG m b (n' + 1) st st.carry (i + 1) (isCR st.carry) (i + 1) (acc ++ ds.toArray) (fl.or f)
      else if x = 13 then
        let (st, ds, f) := itemLine { st with carry := ⟨[13].toArray⟩ } (if cr then [] else textF b pre s i)
        goG m b n st st.carry (i + 1) (isCR st.carry) (i + 1) (acc ++ ds.toArray) (fl.or f)
      else if cr then goG m b n st ByteArray.empty i false (i + 1) acc fl
      else goG m b n st pre s false (i + 1) acc fl
    | _ => ({ st with carry := pre ++ b.extract s i }, acc.toList, fl)

theorem textF_nil (b : ByteArray) (i : Nat) : textF b ⟨[].toArray⟩ i i = [] := by
  unfold textF
  rw [Nat.sub_self]
  rfl

/-- One step of `goF` on an LF that ends a line. -/
theorem goF_lf (m : Module) (b : ByteArray) (n : Nat) (st : St) (pre : ByteArray) (s i : Nat)
    (acc : Array Delta) (fl : Option Fail) (hp : st.phase = .streaming) (hx : b.get! i = 10) :
    goF m b (n + 1) st pre s false i acc fl =
      (let (st, ds, f) := itemLine { st with carry := ⟨[].toArray⟩ } (textF b pre s i)
       goF m b n st st.carry (i + 1) (isCR st.carry) (i + 1) (acc ++ ds.toArray) (fl.or f)) := by
  rw [goF]
  split
  · simp only [hx, if_true, Bool.false_eq_true, if_false]
  · rename_i h; exact absurd hp h

/-- Reading a data line and the blank line after it, step by step (`goF`). -/
theorem goF_two (m : Module) (b : ByteArray) (n : Nat) (st : St) (pre : ByteArray) (s i : Nat)
    (acc : Array Delta) (fl : Option Fail) (v : List Char)
    (hp : st.phase = .streaming) (hx : b.get! i = 10) (hf : fuseOf b i st (textF b pre s i) = some v) :
    goF m b (n + 2) st pre s false i acc fl =
      (let (st, ds, f) := dataEvent { st with carry := ⟨[].toArray⟩ } v
       goF m b n st st.carry (i + 2) (isCR st.carry) (i + 2) (acc ++ ds.toArray) (fl.or f)) := by
  obtain ⟨hfr, h0, h1, hv⟩ := fuseOf_some b i st _ v hf
  have hI : itemLine { st with carry := ⟨[].toArray⟩ } (textF b pre s i)
      = ({ st with carry := ⟨[].toArray⟩, lines := [String.ofList v] }, [], none) := by
    rw [itemLine_data { st with carry := ⟨[].toArray⟩ } _ v hfr hv]
    simp only [h0, List.nil_append]
  have hB : itemLine { st with carry := ⟨[].toArray⟩, lines := [String.ofList v] } []
      = dataEvent { st with carry := ⟨[].toArray⟩ } v :=
    itemLine_blank { st with carry := ⟨[].toArray⟩ } v hfr h0
  have hc : isCR ⟨[].toArray⟩ = false := rfl
  rw [goF_lf m b (n + 1) st pre s i acc fl hp hx, hI]
  simp only [hc]
  rw [goF_lf m b n { st with carry := ⟨[].toArray⟩, lines := [String.ofList v] } ⟨[].toArray⟩ (i + 1) (i + 1)
    _ _ hp h1, textF_nil]
  simp only [hB, Array.append_empty, Option.or_none]

theorem goG_eq (m : Module) (b : ByteArray) : ∀ (n : Nat) (st : St) (pre : ByteArray) (s : Nat) (cr : Bool)
    (i : Nat) (acc : Array Delta) (fl : Option Fail),
    goG m b n st pre s cr i acc fl = goF m b n st pre s cr i acc fl
  | 0, st, pre, s, cr, i, acc, fl => by rw [goG, goF]
  | n + 1, st, pre, s, cr, i, acc, fl => by
    cases hph : st.phase with
    | streaming =>
      by_cases hx : b.get! i = 10
      · cases cr with
        | true =>
          rw [goG, goF]
          simp only [hph, hx, if_true]
          exact goG_eq m b n _ _ _ _ _ _ _
        | false =>
          cases n with
          | zero =>
            rw [goG, goF]
            simp only [hph, hx, if_true, Bool.false_eq_true, if_false]
            simp only [goG_eq m b 0]
          | succ n' =>
            cases hf : fuseOf b i st (textF b pre s i) with
            | some v =>
              rw [goF_two m b n' st pre s i acc fl v hph hx hf, goG]
              simp only [hph, hx, if_true, Bool.false_eq_true, if_false, hf]
              simp only [goG_eq m b n']
            | none =>
              rw [goG, goF]
              simp only [hph, hx, if_true, Bool.false_eq_true, if_false, hf]
              simp only [goG_eq m b (n' + 1)]
      · rw [goG, goF]
        simp only [hph, hx, if_false]
        split
        · simp only [goG_eq m b n]
        · split
          · simp only [goG_eq m b n]
          · simp only [goG_eq m b n]
    | _ => rw [goG, goF]; simp only [hph]

/-! ## A line made a list once, its length known -/
/-- Whether the `k` bytes of the line from its byte `j` are all ASCII. -/
def asciiFrom (b pre : ByteArray) (s : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, j => decide ((byteAt b pre s j).toNat < 0x80) && asciiFrom b pre s k (j + 1)

/-- The `k` bytes of the line from its byte `j`, each read as one character. -/
def ascL (b pre : ByteArray) (s : Nat) : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, j => Char.ofNat (byteAt b pre s j).toNat :: ascL b pre s k (j + 1)

/-- `ascL` made from its last character back, in front of `acc`: one cell per character. -/
def consAsc (b pre : ByteArray) (s j0 : Nat) : Nat → List Char → List Char
  | 0, acc => acc
  | k + 1, acc => consAsc b pre s j0 k (Char.ofNat (byteAt b pre s (j0 + k)).toNat :: acc)

theorem ascL_length (b pre : ByteArray) (s : Nat) : ∀ (k j : Nat), (ascL b pre s k j).length = k
  | 0, _ => rfl
  | k + 1, j => by simp only [ascL, List.length_cons, ascL_length b pre s k (j + 1)]

theorem ascL_snoc (b pre : ByteArray) (s : Nat) : ∀ (k j : Nat),
    ascL b pre s (k + 1) j = ascL b pre s k j ++ [Char.ofNat (byteAt b pre s (j + k)).toNat]
  | 0, j => by simp [ascL]
  | k + 1, j => by
    rw [ascL, ascL_snoc b pre s k (j + 1), ascL, List.cons_append, show j + 1 + k = j + (k + 1) by omega]

theorem consAsc_eq (b pre : ByteArray) (s j0 : Nat) : ∀ (k : Nat) (acc : List Char),
    consAsc b pre s j0 k acc = ascL b pre s k j0 ++ acc
  | 0, acc => rfl
  | k + 1, acc => by
    rw [consAsc, consAsc_eq b pre s j0 k, ascL_snoc, List.append_assoc]
    rfl

theorem decL_ascii (b pre : ByteArray) (s : Nat) : ∀ (k j : Nat) (out : Array Char),
    asciiFrom b pre s k j = true → decL b pre s k j out 0 0 = out ++ (ascL b pre s k j).toArray
  | 0, j, out, _ => by simp [decL, ascL]
  | k + 1, j, out, h => by
    simp only [asciiFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [decL]
    simp only [if_pos h.1]
    rw [decL_ascii b pre s k (j + 1) _ h.2, ascL]
    apply Array.toList_inj.mp
    simp

/-- The characters of the line being read and how many they are: an ASCII line read one byte one
character (`consAsc`), any other decoded (`decL`). -/
def textN (b pre : ByteArray) (s i : Nat) : List Char × Nat :=
  let k := pre.size + (i - s)
  if asciiFrom b pre s k 0 then (consAsc b pre s 0 k [], k)
  else let a := decL b pre s k 0 #[] 0 0; (a.toList, a.size)

theorem textN_fst (b pre : ByteArray) (s i : Nat) : (textN b pre s i).1 = textF b pre s i := by
  unfold textN textF
  dsimp only
  split
  · rename_i h
    simp only [consAsc_eq, List.append_nil]
    rw [decL_ascii b pre s _ 0 #[] h]
    simp
  · rfl

theorem textN_snd (b pre : ByteArray) (s i : Nat) : (textN b pre s i).2 = (textF b pre s i).length := by
  rw [← textN_fst]
  unfold textN
  dsimp only
  split
  · simp only [consAsc_eq, List.append_nil, ascL_length]
  · simp


theorem span_loop_append (p : Char → Bool) : ∀ (l acc : List Char),
    (List.span.loop p l acc).1 ++ (List.span.loop p l acc).2 = acc.reverse ++ l
  | [], acc => by simp [List.span.loop]
  | a :: l, acc => by
    unfold List.span.loop
    cases p a
    · simp
    · rw [span_loop_append p l (a :: acc)]; simp

theorem span_append (p : Char → Bool) (l : List Char) : (l.span p).1 ++ (l.span p).2 = l := by
  unfold List.span
  rw [span_loop_append]
  simp

/-- `dataVal l` with the length of the value, `len` being the length of `l`. -/
def dataValN (l : List Char) (len : Nat) : Option (List Char × Nat) :=
  if l = [] then none else
  let (name, rest) := l.span (fun c => c != ':')
  if name = "data".toList then
    some (match rest with
      | ':' :: ' ' :: v => (v, len - 6)
      | ':' :: v => (v, len - 5)
      | _ => ([], 0))
  else none

theorem dataValN_eq (l : List Char) : dataValN l l.length = (dataVal l).map (fun v => (v, v.length)) := by
  unfold dataValN dataVal
  by_cases h0 : l = []
  · simp [h0]
  · simp only [if_neg h0]
    have hl : l = (l.span (fun c => c != ':')).1 ++ (l.span (fun c => c != ':')).2 :=
      (span_append _ l).symm
    generalize l.span (fun c => c != ':') = sp at hl
    obtain ⟨name, rest⟩ := sp
    simp only at hl ⊢
    by_cases hn : name = "data".toList
    · simp only [hn, if_true, Option.map_some]
      rw [hl, hn]
      congr 1
      split
      · simp
      · simp
      · simp
    · simp only [hn, if_false, Option.map_none]

/-- `readCs` with the length of `cs` given. -/
def readCsN (cs : List Char) (n : Nat) : Option Json :=
  match Spec.Stream.Lenient.run [] (.val (n + 1) cs) with
  | some (j, r) => if Spec.Stream.Lenient.skipWs r = [] then some j else none
  | none => none

theorem readCsN_eq (cs : List Char) : readCsN cs cs.length = readCs cs := rfl

/-- `dataEvent` with the length of `v` given. -/
def dataEventN (st : St) (v : List Char) (n : Nat) : St × List Delta × Option Fail :=
  match (if v = "[DONE]".toList then some (Json.str "[DONE]") else readCsN v n) with
  | none => ({ st with lines := [String.ofList v], phase := .failed }, [], some (.malformed "stream event that is not JSON"))
  | some e =>
    if safe st e then
      let setup := st.setup
      let started := st.started
      let phase := st.phase
      let wire := st.wire
      let calls := st.calls
      let forwarded := st.forwarded
      match eventR st e with
      | .error f =>
        let z := Spec.Stream.start setup.profile.module
        ({ z with setup := setup, started := started, phase := phase, wire := wire, calls := calls,
                  forwarded := forwarded }, [], some f)
      | .ok (s, ds) =>
        let (s, ds) := noteR { s with setup := setup, started := started, phase := phase, wire := wire,
                                      calls := calls, forwarded := forwarded } ds
        (s, ds, none)
    else
      match eventR st e with
      | .error f =>
        let lines := [String.ofList v]
        ({ st with lines, phase := .failed }, [], some (checkInBand Spec.readJsonR lines f))
      | .ok (s, ds) => let (s, ds) := noteR (keep st s) ds; (s, ds, none)

theorem dataEventN_eq (st : St) (v : List Char) : dataEventN st v v.length = dataEvent st v := rfl

/-- `fuseOf` with the length of the line given and of the value returned. -/
def fuseOfN (b : ByteArray) (i : Nat) (st : St) (l : List Char) (len : Nat) : Option (List Char × Nat) :=
  match framing st.setup.profile.module with
  | .ndjson => none
  | _ => if st.lines.isEmpty && b.get! (i + 1) == 10 then dataValN l len else none

theorem fuseOfN_eq (b : ByteArray) (i : Nat) (st : St) (l : List Char) :
    fuseOfN b i st l l.length = (fuseOf b i st l).map (fun v => (v, v.length)) := by
  unfold fuseOfN fuseOf
  generalize framing st.setup.profile.module = fr
  cases fr with
  | ndjson => rfl
  | sse => dsimp only; split <;> first | exact dataValN_eq l | rfl
  | frames => dsimp only; split <;> first | exact dataValN_eq l | rfl


/-- `goG` with the characters of a line by `textN` and the length of a value handed on. -/
def goH (m : Module) (b : ByteArray) : Nat → St → ByteArray → Nat → Bool → Nat → Array Delta →
    Option Fail → St × List Delta × Option Fail
  | 0, st, pre, s, _, i, acc, fl => ({ st with carry := pre ++ b.extract s i }, acc.toList, fl)
  | n + 1, st, pre, s, cr, i, acc, fl =>
    match st.phase with
    | .streaming =>
      let x := b.get! i
      if x = 10 then
        if cr then goH m b n st ByteArray.empty (i + 1) false (i + 1) acc fl
        else
          let tl := textN b pre s i
          match n with
          | 0 =>
            let (st, ds, f) := itemLine { st with carry := ⟨[].toArray⟩ } tl.1
            goH m b 0 st st.carry (i + 1) (isCR st.carry) (i + 1) (acc ++ ds.toArray) (fl.or f)
          | n' + 1 =>
            match fuseOfN b i st tl.1 tl.2 with
            | some (v, k) =>
              let (st, ds, f) := dataEventN { st with carry := ⟨[].toArray⟩ } v k
              goH m b n' st st.carry (i + 2) (isCR st.carry) (i + 2) (acc ++ ds.toArray) (fl.or f)
            | none =>
              let (st, ds, f) := itemLine { st with carry := ⟨[].toArray⟩ } tl.1
              goH m b (n' + 1) st st.carry (i + 1) (isCR st.carry) (i + 1) (acc ++ ds.toArray) (fl.or f)
      else if x = 13 then
        let (st, ds, f) := itemLine { st with carry := ⟨[13].toArray⟩ } (if cr then [] else (textN b pre s i).1)
        goH m b n st st.carry (i + 1) (isCR st.carry) (i + 1) (acc ++ ds.toArray) (fl.or f)
      else if cr then goH m b n st ByteArray.empty i false (i + 1) acc fl
      else goH m b n st pre s false (i + 1) acc fl
    | _ => ({ st with carry := pre ++ b.extract s i }, acc.toList, fl)

theorem goH_eq (m : Module) (b : ByteArray) : ∀ (n : Nat) (st : St) (pre : ByteArray) (s : Nat) (cr : Bool)
    (i : Nat) (acc : Array Delta) (fl : Option Fail),
    goH m b n st pre s cr i acc fl = goG m b n st pre s cr i acc fl
  | 0, st, pre, s, cr, i, acc, fl => by rw [goH, goG]
  | n + 1, st, pre, s, cr, i, acc, fl => by
    have h1 := textN_fst b pre s i
    have h2 : (textN b pre s i).2 = (textN b pre s i).1.length := by rw [textN_snd, h1]
    rw [goH, goG]
    cases hph : st.phase with
    | streaming =>
      dsimp only
      by_cases hx : b.get! i = 10
      · simp only [hx, if_true]
        cases cr with
        | true => simp only [if_true]; exact goH_eq m b n _ _ _ _ _ _ _
        | false =>
          simp only [Bool.false_eq_true, if_false]
          cases n with
          | zero => simp only [h1, goH_eq m b 0]
          | succ n' =>
            rw [h2, fuseOfN_eq, h1]
            cases hf : fuseOf b i st (textF b pre s i) with
            | none => simp only [Option.map_none, goH_eq m b (n' + 1)]
            | some v => simp only [Option.map_some, dataEventN_eq, goH_eq m b n']
      · simp only [hx, if_false]
        split
        · simp only [h1, goH_eq m b n]
        · split
          · simp only [goH_eq m b n]
          · simp only [goH_eq m b n]
    | _ => rfl

/-! ## The bytes inside a line passed over at once -/
/-- `asciiFrom` of a line with no carry in front: the bytes of the feed from `j`. -/
def asciiB (b : ByteArray) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, j => decide ((b.get! j).toNat < 0x80) && asciiB b k (j + 1)

/-- `consAsc` of a line with no carry in front: the bytes of the feed from `j0`. -/
def consAscB (b : ByteArray) (j0 : Nat) : Nat → List Char → List Char
  | 0, acc => acc
  | k + 1, acc => consAscB b j0 k (Char.ofNat (b.get! (j0 + k)).toNat :: acc)

theorem byteAt_nil (b pre : ByteArray) (s j : Nat) (h : pre.size = 0) : byteAt b pre s j = b.get! (s + j) := by
  unfold byteAt
  rw [if_neg (by omega), h, Nat.sub_zero]

theorem asciiB_eq (b pre : ByteArray) (s : Nat) (h : pre.size = 0) :
    ∀ (k j : Nat), asciiFrom b pre s k j = asciiB b k (s + j)
  | 0, _ => rfl
  | k + 1, j => by
    simp only [asciiFrom, asciiB, byteAt_nil b pre s j h, asciiB_eq b pre s h k (j + 1), Nat.add_assoc]

theorem consAscB_eq (b pre : ByteArray) (s j0 : Nat) (h : pre.size = 0) :
    ∀ (k : Nat) (acc : List Char), consAsc b pre s j0 k acc = consAscB b (s + j0) k acc
  | 0, _ => rfl
  | k + 1, acc => by
    simp only [consAsc, consAscB, byteAt_nil b pre s _ h, consAscB_eq b pre s j0 h k, Nat.add_assoc]

/-- `textN`, a line with no carry in front read from the feed directly. -/
def textM (b pre : ByteArray) (s i : Nat) : List Char × Nat :=
  let k := pre.size + (i - s)
  if pre.size = 0 ∧ asciiB b k s = true then (consAscB b s k [], k) else textN b pre s i

theorem textM_eq (b pre : ByteArray) (s i : Nat) : textM b pre s i = textN b pre s i := by
  unfold textM
  dsimp only
  split
  · rename_i h
    unfold textN
    dsimp only
    have ha : asciiFrom b pre s (pre.size + (i - s)) 0 = true := by
      rw [asciiB_eq b pre s h.1, Nat.add_zero]; exact h.2
    rw [if_pos ha, consAscB_eq b pre s 0 h.1, Nat.add_zero]
  · rfl

/-- The bytes left at the first LF or CR from index `i` on, `n` bytes left; 0 when there is none. -/
def scan (b : ByteArray) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i => if b.get! i = 10 ∨ b.get! i = 13 then n + 1 else scan b n (i + 1)

theorem scan_le (b : ByteArray) : ∀ (n i : Nat), scan b n i ≤ n
  | 0, _ => Nat.le_refl _
  | n + 1, i => by
    unfold scan
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (scan_le b n (i + 1))

/-- The bytes of a line that are neither LF nor CR, passed over at once. -/
theorem goH_skip (m : Module) (b : ByteArray) (st : St) (pre : ByteArray) (s : Nat) (acc : Array Delta)
    (fl : Option Fail) (hp : st.phase = .streaming) : ∀ (n i : Nat),
    goH m b n st pre s false i acc fl = goH m b (scan b n i) st pre s false (i + (n - scan b n i)) acc fl
  | 0, i => by simp [scan]
  | n + 1, i => by
    by_cases hx : b.get! i = 10 ∨ b.get! i = 13
    · have : scan b (n + 1) i = n + 1 := by simp only [scan, if_pos hx]
      simp only [this, Nat.sub_self, Nat.add_zero]
    · have hs : scan b (n + 1) i = scan b n (i + 1) := by simp only [scan, if_neg hx]
      have hle := scan_le b n (i + 1)
      have h10 : ¬ b.get! i = 10 := fun h => hx (Or.inl h)
      have h13 : ¬ b.get! i = 13 := fun h => hx (Or.inr h)
      rw [hs, show i + (n + 1 - scan b n (i + 1)) = i + 1 + (n - scan b n (i + 1)) by omega,
        ← goH_skip m b st pre s acc fl hp n (i + 1), goH]
      simp only [hp, h10, h13, if_false, Bool.false_eq_true]

/-- `goH` with the bytes of a line that are neither LF nor CR passed over at once (`scan`) and the
characters of a line by `textM`. -/
def goJ (m : Module) (b : ByteArray) (n : Nat) (st : St) (pre : ByteArray) (s : Nat) (cr : Bool) (i : Nat)
    (acc : Array Delta) (fl : Option Fail) : St × List Delta × Option Fail :=
  match n with
  | 0 => ({ st with carry := pre ++ b.extract s i }, acc.toList, fl)
  | k + 1 =>
    match st.phase with
    | .streaming =>
      let x := b.get! i
      if x = 10 then
        if cr then goJ m b k st ByteArray.empty (i + 1) false (i + 1) acc fl
        else
          let tl := textM b pre s i
          match k with
          | 0 =>
            let (st, ds, f) := itemLine { st with carry := ⟨[].toArray⟩ } tl.1
            goJ m b 0 st st.carry (i + 1) (isCR st.carry) (i + 1) (acc ++ ds.toArray) (fl.or f)
          | k' + 1 =>
            match fuseOfN b i st tl.1 tl.2 with
            | some (v, c) =>
              let (st, ds, f) := dataEventN { st with carry := ⟨[].toArray⟩ } v c
              goJ m b k' st st.carry (i + 2) (isCR st.carry) (i + 2) (acc ++ ds.toArray) (fl.or f)
            | none =>
              let (st, ds, f) := itemLine { st with carry := ⟨[].toArray⟩ } tl.1
              goJ m b (k' + 1) st st.carry (i + 1) (isCR st.carry) (i + 1) (acc ++ ds.toArray) (fl.or f)
      else if x = 13 then
        let (st, ds, f) := itemLine { st with carry := ⟨[13].toArray⟩ } (if cr then [] else (textM b pre s i).1)
        goJ m b k st st.carry (i + 1) (isCR st.carry) (i + 1) (acc ++ ds.toArray) (fl.or f)
      else if cr then goJ m b k st ByteArray.empty i false (i + 1) acc fl
      else
        let r := scan b k (i + 1)
        goJ m b r st pre s false (i + 1 + (k - r)) acc fl
    | _ => ({ st with carry := pre ++ b.extract s i }, acc.toList, fl)
termination_by n
decreasing_by
  all_goals first
    | omega
    | (have := scan_le b k (i + 1); omega)

theorem goJ_eq (m : Module) (b : ByteArray) (n : Nat) : ∀ (st : St) (pre : ByteArray) (s : Nat) (cr : Bool)
    (i : Nat) (acc : Array Delta) (fl : Option Fail),
    goJ m b n st pre s cr i acc fl = goH m b n st pre s cr i acc fl := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro st pre s cr i acc fl
    cases n with
    | zero => rw [goJ, goH]
    | succ k =>
      rw [goJ, goH]
      cases hph : st.phase with
      | streaming =>
        dsimp only
        by_cases hx : b.get! i = 10
        · simp only [hx, if_true]
          cases cr with
          | true => simp only [if_true]; exact ih k (by omega) _ _ _ _ _ _ _
          | false =>
            simp only [Bool.false_eq_true, if_false, textM_eq]
            cases k with
            | zero => simp only [ih 0 (by omega)]
            | succ k' =>
              dsimp only
              cases hf : fuseOfN b i st (textN b pre s i).1 (textN b pre s i).2 with
              | none => simp only [ih (k' + 1) (by omega)]
              | some vc =>
                obtain ⟨v, c⟩ := vc
                simp only [ih k' (by omega)]
        · simp only [hx, if_false]
          split
          · simp only [textM_eq, ih k (by omega)]
          · split
            · simp only [ih k (by omega)]
            · rw [ih _ (Nat.lt_succ_of_le (scan_le b k (i + 1))), goH_skip m b st pre s acc fl hph k (i + 1)]
      | _ => rfl

/-- The bytes of feed `b` on a line-framed module, read by index: `goR` on `b.data.toList`. -/
def goB (m : Module) (st : St) (b : ByteArray) : St × List Delta × Option Fail :=
  if b.size = 0 then (st, [], none)
  else goJ m b b.size { st with setup := coreSetup m, wire := coreWire st.wire } st.carry 0 (isCR st.carry) 0 #[] none

theorem goB_eq (m : Module) (st : St) (b : ByteArray) :
    goB m st b = goR m st st.carry.data.toList.reverse b.data.toList := by
  unfold goB goR
  by_cases h : b.size = 0
  · rw [if_pos h]
    have : b.data.toList = [] := List.eq_nil_of_length_eq_zero (by rw [len_data]; exact h)
    rw [this, goA]
    simp only [List.reverse_reverse, Array.toArray_toList]
  · rw [if_neg h, goJ_eq, goH_eq, goG_eq]
    have hd := drop_get b 0 (by omega)
    simp only [List.drop_zero] at hd
    rw [hd, goA_setup, ← hd]
    have := goF_eq m b b.size { st with setup := coreSetup m, wire := coreWire st.wire } st.carry 0 (isCR st.carry) 0 #[] none
      (by omega) (Nat.le_refl _) ⟨rfl, coreWire_idem _⟩ (by rw [isCR_eq, rc_at])
    rw [this, rc_at, List.drop_zero]

end Impl.Lines
