import Spec
/-
Impl.Lines: the bytes of a line-framed stream with the unfinished line kept as a reversed list
(one cons per byte) instead of the state's `ByteArray` converted to a list and back for every byte.

Contract: `bytes_eq` (`bytes m st bs = Spec.Stream.bytes m st bs`).
-/
namespace Impl.Lines
open Spec Spec.Stream

/-- The line-framed bytes with the carry kept reversed (`rc`); `st.carry` is not read. -/
def go (m : Module) (st : St) (rc : List UInt8) : List UInt8 → St × List Delta × Option Fail
  | [] => ({ st with carry := ⟨rc.reverse.toArray⟩ }, [], none)
  | b :: bs =>
    let st1 := { st with setup := coreSetup m, wire := coreWire st.wire }
    if st1.phase ≠ .streaming then Spec.Stream.bytes m { st with carry := ⟨rc.reverse.toArray⟩ } (b :: bs) else
    let cur := if rc = [13] then [] else rc
    if b = 10 then
      if rc = [13] then
        let (st, ds', f') := go m st1 [] bs
        (st, [] ++ ds', none.or f')
      else
        let (st, ds, f) := item { st1 with carry := ⟨[].toArray⟩ } (.line (text cur.reverse))
        let (st, ds', f') := go m st st.carry.data.toList.reverse bs
        (st, ds ++ ds', f.or f')
    else if b = 13 then
      let (st, ds, f) := item { st1 with carry := ⟨[13].toArray⟩ } (.line (text cur.reverse))
      let (st, ds', f') := go m st st.carry.data.toList.reverse bs
      (st, ds ++ ds', f.or f')
    else
      let (st, ds', f') := go m st1 (b :: cur) bs
      (st, [] ++ ds', none.or f')

/-- The bytes, as `Spec.Stream.bytes`: line-framed modules through `go`. -/
def bytes (m : Module) (st : St) (bs : List UInt8) : St × List Delta × Option Fail :=
  match framing m with
  | .frames => Spec.Stream.bytes m st bs
  | _ => go m st st.carry.data.toList.reverse bs

theorem rev13 (rc : List UInt8) : (rc.reverse = [13]) = (rc = [13]) := by
  apply propext; constructor
  · intro h; have := congrArg List.reverse h; simpa using this
  · intro h; subst h; rfl

theorem go_eq (m : Module) (hm : framing m ≠ .frames) :
    ∀ (bs : List UInt8) (st : St) (rc : List UInt8),
      go m st rc bs = Spec.Stream.bytes m { st with carry := ⟨rc.reverse.toArray⟩ } bs := by
  intro bs
  induction bs with
  | nil => intro st rc; rfl
  | cons b bs ih =>
    intro st rc
    have hf : framing (coreSetup m).profile.module = framing m := rfl
    by_cases he : st.phase = .streaming
    · simp only [go, he, ne_eq, not_true_eq_false, ite_false, Spec.Stream.bytes, Spec.Stream.byte, hf]
      cases hfm : framing m with
      | frames => exact absurd hfm hm
      | sse | ndjson =>
        simp only [lineByte, rev13]
        by_cases h10 : b = 10
        · subst h10
          by_cases h13 : rc = [13]
          · subst h13; simp [ih]
          · simp [h13, ih]
        · by_cases h13b : b = 13
          · subst h13b; by_cases h13 : rc = [13]
            · subst h13; simp [ih]
            · simp [h13, ih]
          · by_cases h13 : rc = [13]
            · subst h13; simp [h10, h13b, ih]
            · simp [h10, h13b, h13, ih]
    · simp only [go, he, ne_eq, not_false_eq_true, ite_true]

theorem bytes_eq (m : Module) (st : St) (bs : List UInt8) :
    bytes m st bs = Spec.Stream.bytes m st bs := by
  unfold bytes
  cases hfm : framing m with
  | frames => rfl
  | sse | ndjson =>
    simp only
    rw [go_eq m (by rw [hfm]; intro h; cases h)]
    simp

end Impl.Lines
