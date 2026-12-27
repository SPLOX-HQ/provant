import Spec
import Impl.Prim.Json
/-
Impl.Prim.StreamCore: the headers of an AWS event-stream frame as a loop, the text of a header read
by `Utf8.goR`.
The specification keeps a chat-wire text part by its length (`StreamPart.text`) and reads it back as
that many spaces (`StreamPart.part`). `grow`, `textAfter` and `args` here never read such a part
back: a text kept by its length grows by the length of the delta (`growR`), `textAfterR` asks each
later part whether it is a call or a text that is not empty, by index (`anyAfter`), and a part kept
whole is taken out of the array while it grows (`Array.modify`); `argsR` extends the block's
arguments while the list of blocks is rebuilt (`argsGo`), so that they are extended in place.
`StreamPart.partR`: a text kept by its length read back as that many spaces instead of a list of
characters made first and encoded (24 bytes and more each), at the end of a stream where the turn is
assembled. The spaces are written in 4-KB chunks into a byte array made at the text's size and
copied once into the string (`spacesS`), not pushed one byte at a time onto a string that regrows by
doubling (`spacesA`: about 2.3 times the text resident and a second per 30 MB).
`Stream.noteR`: the deltas of one event noted as a loop (`note` is `Spec.Stream`'s; it is here so
that what calls it can be written again with the rest of `Spec.Stream`).
Contract: `Stream.headersR_eq : @headersR = @headers`; `StreamState.textAfterR_eq`,
`StreamState.growR_eq`, `StreamState.argsR_eq`, `StreamPart.partR_eq`, `Stream.noteR_eq` (`@fR = @f`).
-/
namespace Spec

namespace Stream
open Json

def headersA (acc : Array (String × String)) : (fuel : Nat) → List UInt8 → Option (List (String × String))
  | _, [] => some acc.toList
  | 0, _ => none
  | f + 1, n :: r =>
    let name := r.take n.toNat
    match r.drop n.toNat with
    | [] => none
    | t :: r =>
      if n.toNat > name.length then none
      else if t.toNat = 6 ∨ t.toNat = 7 then
        let len := be (r.take 2)
        if r.length < 2 + len then none
        else headersA (if t.toNat = 7 then
            acc.push (strOf (Utf8.goR (name.map UInt8.toNat) 0 0),
              strOf (Utf8.goR (((r.drop 2).take len).map UInt8.toNat) 0 0))
          else acc) f ((r.drop 2).drop len)
      else
        match fixedSize t.toNat with
        | some k => if r.length < k then none else headersA acc f (r.drop k)
        | none => none

theorem headersA_eq : ∀ (f : Nat) (bs : List UInt8) (acc : Array (String × String)),
    headersA acc f bs = (headers f bs).map (fun hs => acc.toList ++ hs)
  | f, [], acc => by cases f <;> simp [headersA, headers]
  | 0, b :: bs, acc => by simp [headersA, headers]
  | f + 1, n :: r, acc => by
    rw [headersA, headers]
    simp only [Utf8.goR_eq]
    generalize r.drop n.toNat = d
    cases d with
    | nil => rfl
    | cons t r' =>
      simp only []
      by_cases h1 : n.toNat > (r.take n.toNat).length
      · rw [if_pos h1, if_pos h1]; rfl
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : t.toNat = 6 ∨ t.toNat = 7
        · rw [if_pos h2, if_pos h2]
          by_cases h3 : r'.length < 2 + be (r'.take 2)
          · rw [if_pos h3, if_pos h3]; rfl
          · rw [if_neg h3, if_neg h3]
            rw [headersA_eq f]
            cases headers f ((r'.drop 2).drop (be (r'.take 2))) with
            | none => rfl
            | some hs =>
              by_cases h4 : t.toNat = 7
              · simp only [h4, ite_true, Option.map_some, Array.toList_push, List.append_assoc,
                  List.singleton_append, text]
              · simp only [h4, ite_false, Option.map_some]
        · rw [if_neg h2, if_neg h2]
          cases fixedSize t.toNat with
          | none => rfl
          | some k =>
            simp only []
            by_cases h5 : r'.length < k
            · rw [if_pos h5, if_pos h5]; rfl
            · rw [if_neg h5, if_neg h5]; exact headersA_eq f _ acc

def headersR (f : Nat) (bs : List UInt8) : Option (List (String × String)) := headersA #[] f bs

theorem headersR_eq : @headersR = @headers := by
  funext f bs
  rw [headersR, headersA_eq]
  cases headers f bs <;> simp

end Stream

open _root_.Spec.Stream

theorem strOf_replicate_length (n : Nat) : (strOf (List.replicate n ' ')).length = n := by
  rw [strOf_eq, String.length_ofList, List.length_replicate]

theorem strOf_replicate_ne (n : Nat) : (strOf (List.replicate n ' ') != "") = (n != 0) := by
  cases n with
  | zero => rfl
  | succ k =>
    have h : strOf (List.replicate (k + 1) ' ') ≠ "" := by
      intro h
      have := congrArg String.length h
      rw [strOf_replicate_length] at this
      simp at this
    simp [h]

/-- What `textAfter` looks for in a kept part: a tool call, or a text that is not empty (a text kept
by its length: a length that is not 0). -/
def StreamPart.after : StreamPart → Bool
  | .text n _ _ => n != 0
  | .whole x => match x.common with
    | .toolCall .. => true
    | .text s => s != ""
    | _ => false

theorem StreamPart.after_eq (sp : StreamPart) :
    sp.after = (match sp.part.common with
      | .toolCall .. => true
      | .text s => s != ""
      | _ => false) := by
  cases sp with
  | text n s cb => simp only [StreamPart.after, StreamPart.part, strOf_replicate_ne]
  | whole x => rfl

/-- Whether a part of `xs` from index `i` on is `after`, by index. -/
def anyAfter (xs : Array StreamPart) (i : Nat) : Bool :=
  if h : i < xs.size then xs[i].after || anyAfter xs (i + 1) else false
termination_by xs.size - i

theorem anyAfter_eq (xs : Array StreamPart) (i : Nat) :
    anyAfter xs i = (xs.toList.drop i).any StreamPart.after := by
  induction i using anyAfter.induct xs with
  | case1 i h ih =>
    rw [anyAfter, dif_pos h, ih]
    have hl : i < xs.toList.length := by simpa using h
    rw [List.drop_eq_getElem_cons hl]
    simp
  | case2 i h =>
    rw [anyAfter, dif_neg h]
    have hl : xs.toList.length ≤ i := by simpa using h
    rw [List.drop_eq_nil_of_le hl]
    rfl

def StreamState.textAfterR (st : StreamState) (j : Nat) : Bool := anyAfter st.parts (j + 1)

theorem StreamState.textAfterR_eq : @StreamState.textAfterR = @StreamState.textAfter := by
  funext st j
  simp only [StreamState.textAfterR, StreamState.textAfter, anyAfter_eq, StreamState.turnParts]
  rw [← List.map_drop, List.any_map]
  congr 1
  funext sp
  simp only [Function.comp, StreamPart.after_eq]
  cases (StreamPart.part sp).common <;> rfl


theorem modify_eq_set {α : Type} (xs : Array α) (i : Nat) (f : α → α) (x : α) (h : xs[i]? = some x) :
    xs.modify i f = xs.set! i (f x) := by
  have hi : i < xs.size := by
    rcases Nat.lt_or_ge i xs.size with h1 | h1
    · exact h1
    · rw [Array.getElem?_eq_none h1] at h; contradiction
  have hx : xs[i] = x := by
    rw [Array.getElem?_eq_getElem hi] at h
    exact Option.some.inj h
  simp only [Array.modify, Array.modifyM, hi, dite_true, Id.run, hx, Array.set!_eq_setIfInBounds,
    Array.setIfInBounds]
  rfl

/-- `keepPart` on the wire and the module it reads (so that a closure needs nothing else of the
state). -/
def keepPartW (w : WireState) (m : Module) (x : Part) : StreamPart :=
  match w, m, x.common with
  | .chat, .responses _, _ => .whole x
  | .chat, _, .text s => .text s.length x.sealed x.cacheBreakpoint
  | _, _, _ => .whole x

theorem keepPartW_eq (st : StreamState) (x : Part) :
    keepPart st x = keepPartW st.wire st.setup.profile.module x := rfl

/-- `grow` without reading a text kept by its length back as spaces: on the chat wire such a text
grows by the length of `s`; a part kept whole is taken out of the array while it grows
(`Array.modify`), so that its text is not shared and is extended in place. -/
def StreamState.growR (st : StreamState) (key s : String) : StreamState × List Delta :=
  if s = "" then (st, []) else
  match st.block key with
  | some b =>
    match st.parts[b.position]? with
    | some (.text n sl cb) =>
      if splits st.setup.profile.module && st.textAfterR b.position then st.add key ⟨.text s, none, false⟩
      else
        match st.wire, st.setup.profile.module with
        | .chat, .responses _ =>
          (st.setPart b.position (Part.grow s ⟨.text (strOf (List.replicate n ' ')), sl, cb⟩), [.text s])
        | .chat, _ => ({ st with parts := st.parts.set! b.position (.text (n + s.length) sl cb) }, [.text s])
        | .responses .., _ =>
          (st.setPart b.position (Part.grow s ⟨.text (strOf (List.replicate n ' ')), sl, cb⟩), [.text s])
    | some (.whole x) =>
      if x.isText && splits st.setup.profile.module && st.textAfterR b.position then st.add key ⟨.text s, none, false⟩
      else
        let ds := shown x s
        let w := st.wire
        let m := st.setup.profile.module
        ({ st with parts := st.parts.modify b.position fun sp => keepPartW w m (sp.part.grow s) }, ds)
    | none => (st, [])
  | none => (st, [])

theorem StreamState.growR_eq : @StreamState.growR = @StreamState.grow := by
  funext st key s
  unfold StreamState.growR StreamState.grow
  by_cases hs : s = ""
  · simp only [hs, ite_true]
  · simp only [hs, ite_false]
    cases hb : st.block key with
    | none => rfl
    | some b =>
      simp only [StreamState.part]
      cases hp : st.parts[b.position]? with
      | none => rfl
      | some sp =>
        cases sp with
        | text n sl cb =>
          simp only [Option.map_some, StreamPart.part, Part.isText, Bool.true_and, textAfterR_eq]
          split
          · rfl
          · simp only [StreamState.setPart, shown, keepPartW_eq]
            split <;> simp_all [keepPartW, Part.grow, strOf_replicate_length]
        | whole x =>
          simp only [Option.map_some, StreamPart.part, textAfterR_eq]
          split
          · rfl
          · simp only [StreamState.setPart, modify_eq_set _ _ _ _ hp, keepPartW_eq, StreamPart.part]

/-- The blocks with the arguments of the first block of key `key` extended by `s` in place, and
every later block of that key replaced by it. -/
def argsGo (key s : String) : Option OpenBlock → List OpenBlock → List OpenBlock → List OpenBlock
  | _, acc, [] => acc.reverse
  | none, acc, o :: os =>
    if o.key == key then
      let o' := { o with arguments := o.arguments ++ s }
      argsGo key s (some o') (o' :: acc) os
    else argsGo key s none (o :: acc) os
  | some b', acc, o :: os =>
    if o.key == key then argsGo key s (some b') (b' :: acc) os
    else argsGo key s (some b') (o :: acc) os

theorem argsGo_some (key s : String) (b' : OpenBlock) : ∀ (L acc : List OpenBlock),
    argsGo key s (some b') acc L = acc.reverse ++ L.map (fun o => if o.key == key then b' else o)
  | [], acc => by simp [argsGo]
  | o :: os, acc => by
    rw [argsGo]
    by_cases h : (o.key == key) = true
    · have h' : o.key = key := by simpa using h
      rw [if_pos h, argsGo_some key s b' os]; simp [h']
    · have h' : ¬ o.key = key := by simpa using h
      rw [if_neg h, argsGo_some key s b' os]; simp [h']

theorem argsGo_none (key s : String) : ∀ (L acc : List OpenBlock) (b : OpenBlock),
    L.find? (·.key == key) = some b →
    argsGo key s none acc L =
      acc.reverse ++ L.map (fun o => if o.key == key then { b with arguments := b.arguments ++ s } else o)
  | [], acc, b, h => by simp at h
  | o :: os, acc, b, h => by
    rw [argsGo]
    by_cases hk : (o.key == key) = true
    · have hk' : o.key = key := by simpa using hk
      rw [if_pos hk, argsGo_some]
      simp only [List.find?, hk] at h
      cases h
      simp [hk']
    · have hk' : ¬ o.key = key := by simpa using hk
      rw [if_neg hk, argsGo_none key s os (o :: acc) b]
      · simp [hk']
      · have hf : (o.key == key) = false := by simpa using hk
        simp only [List.find?, hf] at h
        exact h

/-- `args` with the arguments of the block extended in place. -/
def StreamState.argsR (st : StreamState) (key s : String) : StreamState × List Delta :=
  match (st.block key).map (·.toolIndex) with
  | some ti =>
    ({ st with blocks := argsGo key s none [] st.blocks },
     match ti with
     | some i => [.args i s]
     | none => [])
  | none => (st, [])

theorem StreamState.argsR_eq : @StreamState.argsR = @StreamState.args := by
  funext st key s
  unfold StreamState.argsR StreamState.args
  cases hb : st.block key with
  | none => simp only [Option.map_none]
  | some b =>
    simp only [Option.map_some]
    have hf : st.blocks.find? (·.key == key) = some b := hb
    have hk := List.find?_some hf
    have hkey : b.key = key := by simpa using hk
    have hany : (st.blocks.any fun x => x.key == key) = true := by
      rw [List.any_eq_true]
      exact ⟨b, List.mem_of_find?_eq_some hf, by simp [hkey]⟩
    rw [argsGo_none key s st.blocks [] b hf]
    simp only [StreamState.setBlock, List.reverse_nil, List.nil_append, hkey]
    rw [if_pos hany]
    cases b.toolIndex <;> rfl

/-- `n` spaces pushed onto `acc` one at a time (a loop; the string grows in place). -/
def spacesA (acc : String) : Nat → String
  | 0 => acc
  | n + 1 => spacesA (acc.push ' ') n

theorem spacesA_toList : ∀ (n : Nat) (acc : String), (spacesA acc n).toList = acc.toList ++ List.replicate n ' '
  | 0, acc => by simp [spacesA]
  | n + 1, acc => by
    rw [spacesA, spacesA_toList n, String.toList_push, List.replicate_succ]
    simp

theorem spacesA_eq (n : Nat) : spacesA "" n = strOf (List.replicate n ' ') := by
  apply String.ext
  rw [spacesA_toList, strOf_eq, String.toList_ofList]
  simp

/-- `n` spaces pushed onto `b` one byte each. -/
def pushSp (b : ByteArray) : Nat → ByteArray
  | 0 => b
  | k + 1 => pushSp (b.push 32) k

/-- 4096 spaces as UTF-8 bytes (a closed term: made once). -/
def spaceChunk : ByteArray := pushSp ByteArray.empty 4096

/-- `n` spaces appended to `b`: whole chunks of 4096 bytes copied in, then the rest one byte each.
Into an array whose capacity is already `n`, every append is in place. -/
def spacesB (b : ByteArray) (n : Nat) : ByteArray :=
  if n < 4096 then pushSp b n else spacesB (b ++ spaceChunk) (n - 4096)
termination_by n
decreasing_by omega

theorem space_push (b : ByteArray) : b.push 32 = b ++ [' '].utf8Encode := by
  rw [List.utf8Encode_singleton]
  apply ByteArray.ext
  simp [String.utf8EncodeChar]

theorem pushSp_eq : ∀ (n : Nat) (b : ByteArray), pushSp b n = b ++ (List.replicate n ' ').utf8Encode
  | 0, b => by simp [pushSp]
  | k + 1, b => by
    rw [pushSp, pushSp_eq k, space_push, ByteArray.append_assoc, ← List.utf8Encode_append]
    rfl

theorem cap_empty (n : Nat) : ByteArray.emptyWithCapacity n = ByteArray.empty := rfl

theorem spacesB_eq (n : Nat) : ∀ (b : ByteArray), spacesB b n = b ++ (List.replicate n ' ').utf8Encode := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b
    rw [spacesB.eq_def]
    split
    · exact pushSp_eq n b
    · rw [ih (n - 4096) (by omega), ByteArray.append_assoc, spaceChunk, pushSp_eq, ByteArray.empty_append,
        ← List.utf8Encode_append, List.replicate_append_replicate, Nat.add_sub_cancel' (by omega)]

theorem spacesB_valid (n : Nat) : (spacesB (ByteArray.emptyWithCapacity n) n).IsValidUTF8 := by
  rw [spacesB_eq, cap_empty, ByteArray.empty_append]
  exact ByteArray.isValidUTF8_utf8Encode

/-- `n` spaces as a string made at its size: the bytes written into an array of capacity `n` (no
regrowth), then one copy into the string. -/
def spacesS (n : Nat) : String :=
  String.ofByteArray (spacesB (ByteArray.emptyWithCapacity n) n) (spacesB_valid n)

theorem spacesS_eq (n : Nat) : spacesS n = strOf (List.replicate n ' ') := by
  rw [strOf_eq, ← String.toByteArray_inj, String.toByteArray_ofList]
  show spacesB (ByteArray.emptyWithCapacity n) n = _
  rw [spacesB_eq, cap_empty, ByteArray.empty_append]

/-- `StreamPart.part` with the spaces of a text kept by its length written at their size
(`spacesS`), not made as a list of characters first nor pushed onto a string that regrows. -/
def _root_.Spec.StreamPart.partR : StreamPart → Part
  | .text n s cb => ⟨.text (spacesS n), s, cb⟩
  | .whole x => x

theorem _root_.Spec.StreamPart.partR_eq : @StreamPart.partR = @StreamPart.part := by
  funext sp
  cases sp with
  | text n s cb => simp only [StreamPart.partR, StreamPart.part, spacesS_eq]
  | whole x => rfl

namespace Stream

/-- `note` as a loop. -/
def noteA (st : St) (acc : Array Delta) : List Delta → St × List Delta
  | [] => (st, acc.toList)
  | d :: ds => if accepts st d then noteA (shows st d) (acc.push d) ds else noteA st acc ds

theorem noteA_eq : ∀ (ds : List Delta) (st : St) (acc : Array Delta),
    noteA st acc ds = ((note st ds).1, acc.toList ++ (note st ds).2)
  | [], st, acc => by simp [noteA, note]
  | d :: ds, st, acc => by
    rw [noteA, note]
    by_cases h : accepts st d = true
    · simp only [h, ite_true]
      rw [noteA_eq ds]
      simp
    · simp only [h, Bool.false_eq_true, ite_false]
      rw [noteA_eq ds]

def noteR (st : St) (ds : List Delta) : St × List Delta := noteA st #[] ds

theorem noteR_eq : @noteR = @note := by
  funext st ds
  rw [noteR, noteA_eq]
  simp

end Stream

end Spec
