import Impl.Mirror.StreamEvents
/-
Impl.Prim.StreamEvents: the events of Anthropic and of Gemini on the stream state, which keeps a
chat-wire text part by its length (`StreamPart.text`) and reads it back as that many spaces
(`StreamPart.part`).

- `anthropicR`: a content_block_delta reads its block's part by its kind only (`StreamPart.shape`:
  a text kept by its length is an empty text with its seal), so that no delta reads the text back.
- `geminiPartsR`: the parts of a Gemini chunk in a loop; the first part of a chunk joins the last
  text part without reading it back (`joinR`: a text kept by its length grows by the length of the
  new text, a part kept whole is taken out of the array while it grows), and the count of the parts
  that are not `nothing` is counted once per chunk and carried along (`geminiPartsGo`), instead of
  counted at every part.

Contract: `anthropicR_eq : @anthropicR = @anthropic`, `geminiPartsR_eq : @geminiPartsR = @geminiParts`.
-/
namespace Spec.Stream
open Json

/-- A kept part as `anthropicDelta` reads it: only its kind matters, so a text kept by its length is
read as an empty text with its seal. -/
def _root_.Spec.StreamPart.shape : StreamPart → Part
  | .text _ s cb => ⟨.text "", s, cb⟩
  | .whole x => x

theorem anthropicDelta_shape (st : St) (key : String) (b : OpenBlock) (sp : StreamPart) (d : Json) :
    anthropicDelta st key b sp.part d = anthropicDelta st key b sp.shape d := by
  cases sp <;> rfl

/-- The content_block_delta of block `b`: its part read by its kind (`StreamPart.shape`). -/
def deltaAt (st : St) (key : String) (b : OpenBlock) (d : Json) : Step :=
  match st.parts[b.position]? with
  | some sp => anthropicDeltaR st key b sp.shape d
  | none => .error (.malformed "content_block_delta")

theorem deltaAt_eq (st : St) (key : String) (b : OpenBlock) (d : Json) :
    deltaAt st key b d = (match st.part b.position with
      | some x => anthropicDelta st key b x d
      | none => .error (.malformed "content_block_delta")) := by
  simp only [deltaAt, StreamState.part, anthropicDeltaR_eq]
  cases st.parts[b.position]? with
  | none => rfl
  | some sp => exact (anthropicDelta_shape st key b sp d).symm

/-- `anthropic` with the content_block_delta read by `deltaAt`. -/
def anthropicR (st : St) (e : Json) : Step :=
  match e.getStr "type" with
  | some "error" => .error (Fail.inBand Anthropic.classifyR e)
  | some "message_start" =>
    .ok (anthropicMeterR { st with usage := anthropicUsageR st.usage (e.path ["message", "usage"]) } (e.path ["message", "usage"]), [])
  | some "content_block_start" =>
    match e.getNat "index", (e.field? "content_block").bind Anthropic.responseBlock with
    | some i, some b =>
      if i = st.opened then
        let x := Anthropic.partR (tag st) b
        let native := match b with
          | .raw j => j.compactR
          | _ => ""
        .ok (st.addCall (toString i) st.parts.size x "" native)
      else .error (.malformed "a content block out of order")
    | _, _ => .error (.malformed "content_block_start")
  | some "content_block_delta" =>
    match e.getNat "index", e.field? "delta" with
    | some i, some d =>
      match st.block (toString i) with
      | some b => deltaAt st (toString i) b d
      | none => .error (.malformed "content_block_delta")
    | _, _ => .error (.malformed "content_block_delta")
  | some "message_delta" =>
    let st := anthropicMeterR { st with usage := anthropicUsageR st.usage (e.field? "usage") } (e.field? "usage")
    match (e.field? "delta").bind (·.getStr "stop_reason") with
    | some r =>
      let code := match e.path ["delta", "stop_details"] with
        | some dt => (dt.field? "category").bind str?
        | none => st.refusal.bind (·.2)
      .ok ({ st with stop := some (Anthropic.stopReason r),
                     refusal := if r = "refusal" then some (.policy, code) else none }, [])
    | none => .ok (st, [])
  | some "content_block_stop" =>
    match e.getNat "index" with
    | some i => .ok (st.endBlock (toString i), [])
    | none => .ok (st, [])
  | some "message_stop" => .ok ({ st with finished := true }, [])
  | _ => .ok (st, [])

theorem anthropicR_eq : @anthropicR = @anthropic := by
  funext st e
  simp only [anthropicR, anthropic, deltaAt_eq, Anthropic.classifyR_eq, Anthropic.partR_eq, Json.compactR_eq,
    anthropicMeterR_eq, anthropicUsageR_eq]
  rfl

/-! ### Gemini -/

theorem replicate_append_length (n : Nat) (b : String) :
    (strOf (List.replicate n ' ') ++ b).length = n + b.length := by
  rw [String.length_append, strOf_replicate_length]

theorem replicate_append_empty (n : Nat) (b : String) :
    (strOf (List.replicate n ' ') ++ b = "") = (n = 0 ∧ b = "") := by
  apply propext
  rw [← String.length_eq_zero_iff, replicate_append_length, ← String.length_eq_zero_iff]
  omega

/-- Whether a kept part reads back as `nothing`, without reading it back. -/
def _root_.Spec.StreamPart.nothingS : StreamPart → Bool
  | .text n s _ => n == 0 && s.isNone
  | .whole x => nothing x

theorem nothingS_eq (sp : StreamPart) : sp.nothingS = nothing sp.part := by
  cases sp with
  | text n s cb =>
    simp only [StreamPart.nothingS, StreamPart.part, nothing]
    have h : (Common.text (strOf (List.replicate n ' ')) = Common.text "") = (n = 0) := by
      apply propext
      constructor
      · intro h
        have h2 : strOf (List.replicate n ' ') = "" := by injection h
        have := congrArg String.length h2
        rw [strOf_replicate_length] at this
        exact this
      · intro h; subst h; rfl
    simp only [h]
    cases n <;> simp
  | whole x => rfl

/-- `geminiPart`'s count of the parts that are not `nothing`, on the kept parts. -/
def countNN (st : St) : Nat := (st.parts.toList.filter fun sp => !sp.nothingS).length

theorem countNN_eq (st : St) : countNN st = (st.turnParts.filter (!nothing ·)).length := by
  simp only [countNN, StreamState.turnParts, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro sp _
  simp only [Function.comp, nothingS_eq]

theorem countNN_addWhole (st : St) (j : Nat) (x : Part) (args : String) :
    countNN (st.addWhole j x args).1 = countNN st + (if (keepPart st x).nothingS then 0 else 1) := by
  have hp : (st.addWhole j x args).1.parts = st.parts.push (keepPart st x) := by
    unfold StreamState.addWhole
    split <;> rfl
  simp only [countNN, hp, Array.toList_push, List.filter_append, List.length_append]
  cases h : (keepPart st x).nothingS <;> simp [h]

/-- A text kept by its length `n`, joined by text `b` of a part with signature `sig` that is not a
thought, kept on the chat wire (`keepPart` of `Gemini.neutral`). -/
def joinText (tg : Tag) (n : Nat) (b : String) (sig : Option String) : StreamPart :=
  match sig with
  | some g => if n = 0 ∧ b = "" then .whole ⟨.artifact, some ⟨tg, g⟩, false⟩ else .text (n + b.length) (some ⟨tg, g⟩) false
  | none => .text (n + b.length) none false

/-- `geminiPart`'s joining of the chunk's first part to the last part so far: a text kept by its length
grows by the length of the text on the chat wire, a part kept whole is taken out of the array while it
grows. -/
def joinR (st : St) (first : Bool) (g : Gemini.GPart) : Option (St × List Delta) :=
  match first, st.parts[st.parts.size - 1]?, g with
  | true, some (.text n sl cb), ⟨.text b, th, sig⟩ =>
    if sl.isNone && !th && st.parts.size > 0 then
      match st.wire, st.setup.profile.module with
      | .chat, .responses _ =>
        some (st.setPart (st.parts.size - 1)
          (Gemini.neutral (tag st) ⟨.text (strOf (List.replicate n ' ') ++ b), th, sig⟩), if th then [.reasoning b] else [.text b])
      | .chat, _ => some ({ st with parts := st.parts.set! (st.parts.size - 1) (joinText (tag st) n b sig) }, [.text b])
      | .responses .., _ =>
        some (st.setPart (st.parts.size - 1)
          (Gemini.neutral (tag st) ⟨.text (strOf (List.replicate n ' ') ++ b), th, sig⟩), if th then [.reasoning b] else [.text b])
    else none
  | true, some (.whole x), ⟨.text b, th, sig⟩ =>
    if joinable x th && st.parts.size > 0 then
      let tg := tag st
      let w := st.wire
      let m := st.setup.profile.module
      some ({ st with parts := st.parts.modify (st.parts.size - 1) fun sp =>
                keepPartW w m (Gemini.neutral tg ⟨.text (textOf sp.part ++ b), th, sig⟩) },
            if th then [.reasoning b] else [.text b])
    else none
  | _, _, _ => none

theorem keep_join (st : St) (n : Nat) (b : String) (sig : Option String)
    (hw : st.wire = .chat) (hm : ∀ h, st.setup.profile.module ≠ .responses h) :
    keepPart st (Gemini.neutral (tag st) ⟨.text (strOf (List.replicate n ' ') ++ b), false, sig⟩)
      = joinText (tag st) n b sig := by
  rw [keepPartW_eq, hw]
  cases hmod : st.setup.profile.module with
  | responses h => exact absurd hmod (hm h)
  | _ =>
    cases sig with
    | none =>
      simp only [Gemini.neutral, joinText, keepPartW]
      rw [replicate_append_length]
    | some g0 =>
      simp only [Gemini.neutral, joinText]
      by_cases h0 : n = 0 ∧ b = ""
      · have h1 : (strOf (List.replicate n ' ') ++ b = "") := by rw [replicate_append_empty]; exact h0
        rw [if_pos h1, if_pos h0]
        rfl
      · have h1 : ¬ (strOf (List.replicate n ' ') ++ b = "") := by rw [replicate_append_empty]; exact h0
        rw [if_neg h1, if_neg h0]
        simp only [keepPartW]
        rw [replicate_append_length]

theorem geminiPart_eq (st : St) (first : Bool) (g : Gemini.GPart) :
    geminiPart st first g = (match joinR st first g with
      | some r => r
      | none => st.addWhole (countNN st) (Gemini.neutral (tag st) g)
          (match g.data with
           | .call _ a _ => (Json.obj a).compact
           | _ => "")) := by
  unfold geminiPart joinR
  simp only [StreamState.part, countNN_eq]
  cases first with
  | false => cases st.parts[st.parts.size - 1]? <;> rfl
  | true =>
    cases hp : st.parts[st.parts.size - 1]? with
    | none => rfl
    | some sp =>
      rcases g with ⟨data, th, sig⟩
      cases data with
      | text b =>
        cases sp with
        | text n sl cb =>
          simp only [Option.map_some, StreamPart.part]
          have hj : joinable ⟨.text (strOf (List.replicate n ' ')), sl, cb⟩ th = (sl.isNone && !th) := by
            cases sl <;> cases th <;> rfl
          rw [hj]
          by_cases hc : (sl.isNone && !th && Decidable.decide (st.parts.size > 0)) = true
          · rw [if_pos hc, if_pos hc]
            have hth : th = false := by cases th <;> simp_all
            have hsl : sl = none := by cases sl <;> simp_all
            subst hth; subst hsl
            simp only [textOf]
            cases hw : st.wire with
            | chat =>
              cases hm : st.setup.profile.module with
              | responses h => rfl
              | _ =>
                simp only [StreamState.setPart]
                rw [keep_join st n b sig hw (fun h e => by rw [hm] at e; cases e)]
                simp only [hw, Bool.false_eq_true, ite_false]
            | responses k o => rfl
          · rw [if_neg hc, if_neg hc]
        | whole x =>
          simp only [Option.map_some, StreamPart.part]
          by_cases hj : (joinable x th && Decidable.decide (st.parts.size > 0)) = true
          · simp only [hj, ite_true, StreamState.setPart, modify_eq_set _ _ _ _ hp, keepPartW_eq, StreamPart.part]
          · simp only [hj, ite_false, Bool.false_eq_true]
      | _ => cases sp <;> rfl

/-- `geminiParts` with the count of the parts that are not `nothing` carried along (`k`: none when
not known yet; counted once, then kept up to date at every part added). -/
def geminiPartsGo (st : St) (first : Bool) (k : Option Nat) (acc : Array Delta) : List Gemini.GPart → St × List Delta
  | [] => (st, acc.toList)
  | g :: gs =>
    match joinR st first g with
    | some (st', ds) => geminiPartsGo st' false none (acc ++ ds.toArray) gs
    | none =>
      let c := k.getD (countNN st)
      let x := Gemini.neutral (tag st) g
      let args := match g.data with
        | .call _ a _ => (Json.obj a).compactR
        | _ => ""
      let nn := (keepPart st x).nothingS
      let (st', ds) := st.addWhole c x args
      geminiPartsGo st' false (some (if nn then c else c + 1)) (acc ++ ds.toArray) gs

theorem geminiPartsGo_eq : ∀ (gs : List Gemini.GPart) (st : St) (first : Bool) (k : Option Nat) (acc : Array Delta),
    (k = none ∨ k = some (countNN st)) →
    geminiPartsGo st first k acc gs = ((geminiParts st first gs).1, acc.toList ++ (geminiParts st first gs).2)
  | [], st, first, k, acc, _ => by simp [geminiPartsGo, geminiParts]
  | g :: gs, st, first, k, acc, hk => by
    rw [geminiPartsGo, geminiParts, geminiPart_eq]
    simp only [Json.compactR_eq]
    cases hj : joinR st first g with
    | some r =>
      rcases r with ⟨st', ds⟩
      simp only []
      rw [geminiPartsGo_eq gs st' false none (acc ++ ds.toArray) (Or.inl rfl)]
      simp
    | none =>
      simp only []
      have hc : k.getD (countNN st) = countNN st := by
        rcases hk with h | h <;> subst h <;> rfl
      rw [hc]
      rw [geminiPartsGo_eq gs _ false _ _ (Or.inr (by rw [countNN_addWhole]; cases (keepPart st _).nothingS <;> simp))]
      simp

/-- `geminiParts` as a loop. -/
def geminiPartsR (st : St) (first : Bool) (gs : List Gemini.GPart) : St × List Delta :=
  geminiPartsGo st first none #[] gs

theorem geminiPartsR_eq : @geminiPartsR = @geminiParts := by
  funext st first gs
  rw [geminiPartsR, geminiPartsGo_eq gs st first none #[] (Or.inl rfl)]
  simp

end Spec.Stream
