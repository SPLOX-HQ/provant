import Impl.Mirror.StreamEventsB
/-
Impl.Prim.StreamItem: the events that cannot fail.

`Spec.Stream.item` keeps the state before a unit while the module reads the unit's event: `keep`
restores six fields from it, and it is the state answered (with phase `failed`) when the event
fails. The state the event changes shares its part array, its open blocks and their texts with it,
so a part that grows (a reasoning text, a text kept whole, a tool call's arguments) is copied at
every delta. `safe s e` says that event `e` cannot fail on the state `s` its unit left (`safe_ok`);
for such an event `itemR` (Impl/Mirror/Stream.lean) reads the six fields first and lets the state
before go, so that the event updates its state in place. Safe, by module:
- chat dialects and Mistral (`chatSafe`): `[DONE]`, or a chunk without an error whose tool call
  fragments all name a call already open: chunks of text, reasoning and argument deltas. The
  reasoning, text and refusal read before the fragments only add blocks (`KeysIn`), so every
  fragment still finds its call (`callsFold_ok`); `chat` is read in three pieces (`chatCut`, equal
  to it by `rfl`);
- OpenAI Responses (`respSafe`): any event but response.completed, response.incomplete,
  response.failed, error and response.output_item.done, or any event once the response ended: the
  text, reasoning and argument deltas;
- Gemini (`gemSafe`): a chunk without an error whose first candidate's parts read;
- Anthropic (`anthSafe`): a content_block_delta of an open block that passes `anthropicDelta`'s
  checks (`deltaSafe`: its type, its member, a text not out of order), a content_block_start of the
  next block whose block reads, and a content_block_stop, so that a stream of many blocks pushes each
  to the part array in place;
- any other event, and every event of another module, is not safe and takes the path as written.

Contract: `safe_ok : safe s e = true → ∃ r, eventR s e = .ok r`.
-/
namespace Spec.Stream
open Json

/-! ## Blocks are only added (`KeysIn`) -/

/-- Every key of a block of `l` is the key of a block of `l'`. -/
def KeysIn (l l' : List OpenBlock) : Prop :=
  ∀ k, (l.find? (·.key == k)).isSome = true → (l'.find? (·.key == k)).isSome = true

theorem keysIn_refl (l : List OpenBlock) : KeysIn l l := fun _ h => h

theorem keysIn_trans {l1 l2 l3 : List OpenBlock} (h1 : KeysIn l1 l2) (h2 : KeysIn l2 l3) : KeysIn l1 l3 :=
  fun k h => h2 k (h1 k h)

theorem keysIn_setBlock (st : St) (b : OpenBlock) : KeysIn st.blocks (st.setBlock b).blocks := by
  intro k h
  rw [List.find?_isSome] at h
  obtain ⟨o, ho, hk⟩ := h
  unfold StreamState.setBlock
  split
  · rw [List.find?_isSome]
    refine ⟨if o.key == b.key then b else o, List.mem_map_of_mem ho, ?_⟩
    by_cases hb : o.key = b.key
    · simp only [hb, beq_self_eq_true, ite_true]
      rw [← hb]; exact hk
    · have : (o.key == b.key) = false := by simpa using hb
      simp only [this]
      exact hk
  · rw [List.find?_isSome]
    exact ⟨o, List.mem_append_left _ ho, hk⟩

theorem keysIn_add (st : St) (key : String) (x : Part) (native : String) :
    KeysIn st.blocks (st.add key x native).1.blocks :=
  keysIn_setBlock st _

theorem keysIn_grow (st : St) (key s : String) : KeysIn st.blocks (st.grow key s).1.blocks := by
  unfold StreamState.grow
  split
  · exact keysIn_refl _
  · split
    · split
      · split
        · exact keysIn_add _ _ _ _
        · exact keysIn_refl _
      · exact keysIn_refl _
    · exact keysIn_refl _

theorem keysIn_reseal (st : St) (key : String) (f : String → String) : KeysIn st.blocks (st.reseal key f).blocks := by
  unfold StreamState.reseal
  split
  · split
    · exact keysIn_refl _
    · exact keysIn_refl _
  · exact keysIn_refl _

theorem keysIn_text (st : St) (s : String) : KeysIn st.blocks (st.text s).1.blocks := by
  unfold StreamState.text
  split
  · exact keysIn_refl _
  · split
    · exact keysIn_grow _ _ _
    · exact keysIn_add _ _ _ _

theorem keysIn_pair {p : St × List Delta} {a : St} {ds : List Delta} {l : List OpenBlock} (h : p = (a, ds))
    (hk : KeysIn l p.1.blocks) : KeysIn l a.blocks := by
  subst h; exact hk

theorem keysIn_reason (st : St) (s sl : String) : KeysIn st.blocks (st.reason s sl).1.blocks := by
  unfold StreamState.reason
  split
  · exact keysIn_refl _
  · split
    · split
      rename_i st' ds heq
      exact keysIn_trans (keysIn_pair heq (keysIn_grow _ _ _)) (keysIn_reseal _ _ _)
    · exact keysIn_add _ _ _ _

theorem keysIn_args (st : St) (key s : String) : KeysIn st.blocks (st.args key s).1.blocks := by
  unfold StreamState.args
  split
  · exact keysIn_setBlock _ _
  · exact keysIn_refl _

theorem keysIn_args_of (st X : St) (key s : String) (hX : X.blocks = st.blocks) :
    KeysIn st.blocks (X.args key s).1.blocks := by
  rw [← hX]; exact keysIn_args X key s

theorem keysIn_thinkText (st : St) (s : String) : KeysIn st.blocks (st.thinkText s).1.blocks := by
  unfold StreamState.thinkText
  simp only []
  split
  · exact keysIn_text _ _
  · split
    · split
      · refine keysIn_trans ?_ (keysIn_text _ _)
        try dsimp only
        refine keysIn_trans ?_ (keysIn_grow _ _ _)
        refine keysIn_trans ?_ (keysIn_add _ _ _ _)
        exact keysIn_refl _
      · try dsimp only
        refine keysIn_trans ?_ (keysIn_grow _ _ _)
        refine keysIn_trans ?_ (keysIn_add _ _ _ _)
        exact keysIn_refl _
    · split
      · exact keysIn_refl _
      · refine keysIn_trans ?_ (keysIn_text _ _)
        exact keysIn_refl _
  · split
    · refine keysIn_trans ?_ (keysIn_text _ _)
      try dsimp only
      refine keysIn_trans ?_ (keysIn_grow _ _ _)
      exact keysIn_refl _
    · try dsimp only
      exact keysIn_grow _ _ _

/-! ## Chat dialects and Mistral -/

/-- Every tool call fragment names a call open among `l`. -/
def callsOpen (l : List OpenBlock) (tcs : List Json) : Bool :=
  tcs.all fun d => match d.getNat "index" with
    | some i => (l.find? (·.key == "call" ++ toString i)).isSome
    | none => false

theorem callsOpen_mono {l l' : List OpenBlock} (h : KeysIn l l') :
    ∀ tcs : List Json, callsOpen l tcs = true → callsOpen l' tcs = true := by
  intro tcs hc
  unfold callsOpen at hc ⊢
  rw [List.all_eq_true] at hc ⊢
  intro d hd
  have := hc d hd
  revert this
  cases d.getNat "index" with
  | none => simp
  | some i => exact h _

theorem chatCall_open (st : St) (ds : List Delta) (d : Json) (i : Nat) (b : OpenBlock)
    (hi : d.getNat "index" = some i) (hb : st.block ("call" ++ toString i) = some b) :
    ∃ st' ds', chatCall (st, ds) d = some (st', ds') ∧ KeysIn st.blocks st'.blocks := by
  unfold chatCall
  simp only [hi, hb, bind, Option.bind]
  split
  · generalize hp : StreamState.args _ _ _ = p
    obtain ⟨st', ds'⟩ := p
    exact ⟨st', ds ++ ds', rfl, keysIn_pair hp (keysIn_args_of _ _ _ _ rfl)⟩
  · generalize hp : StreamState.args _ _ _ = p
    obtain ⟨st', ds'⟩ := p
    exact ⟨st', ds ++ ds', rfl, keysIn_pair hp (keysIn_args_of _ _ _ _ rfl)⟩

theorem callsFold_ok : ∀ (tcs : List Json) (st : St) (ds : List Delta),
    callsOpen st.blocks tcs = true → ∃ r, tcs.foldlM chatCall (st, ds) = some r
  | [], st, ds, _ => ⟨_, rfl⟩
  | d :: tcs, st, ds, h => by
    have h' := h
    unfold callsOpen at h'
    rw [List.all_cons, Bool.and_eq_true] at h'
    obtain ⟨h1, h2⟩ := h'
    split at h1
    · rename_i i hi
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨st', ds', hc, hk⟩ := chatCall_open st ds d i b hi hb
      rw [List.foldlM_cons, hc]
      exact callsFold_ok tcs st' ds' (callsOpen_mono hk tcs h2)
    · simp at h1

theorem callsFold_ne_none (tcs : List Json) (st : St) (ds : List Delta) (h : callsOpen st.blocks tcs = true) :
    tcs.foldlM chatCall (st, ds) ≠ none := by
  obtain ⟨r, hr⟩ := callsFold_ok tcs st ds h
  rw [hr]; exact Option.some_ne_none r

/-! `chat` with its delta cut in three (proof only: `chatCut_eq`). -/

def chatTail3 (st : St) (ds1 ds2 : List Delta) (ch d : Json) (str : String → String) : Step :=
  let st := if str "refusal" = "" then st else
    { st.setBlock ⟨"refusal", 0, "", "", none⟩ with refusal := st.refusal.or (some (.policy, none)) }
  let lp : List Delta := match st.setup.profile.module, ch.field? "logprobs" with
    | .chat _ _, some j => if j = .null then [] else [.logprobs j]
    | _, _ => []
  match ((d.getArr "tool_calls").getD []).foldlM chatCall (st, []) with
  | some (st, ds3) => .ok (st, ds1 ++ ds2 ++ ds3 ++ lp)
  | none => .error (.malformed "a tool call delta")

def chatTail2 (st : St) (ds1 : List Delta) (ch d : Json) (tx : String) (str : String → String) : Step :=
  let p := match Chat.flavor st.setup.profile.module with
    | .dialect .think _ => st.thinkText tx
    | _ => st.text tx
  chatTail3 p.1 ds1 p.2 ch d str

def chatTail1 (st : St) (ch d : Json) (th tx : String) (str : String → String) (details : String) : Step :=
  let p := match Chat.flavor st.setup.profile.module with
    | .dialect .reasoningContent _ => st.reason (str "reasoning_content") ""
    | .dialect .reasoning _ => st.reason (str "reasoning") ""
    | .dialect .reasoningDetails _ => st.reason (str "reasoning") details
    | .dialect .encryptedOnMessage _ => st.reason (str "reasoning_content") (str "encrypted_content")
    | .mistral => st.reason th ""
    | _ => (st, [])
  chatTail2 p.1 p.2 ch d tx str

def chatCut (st : St) (e : Json) : Step :=
  if e = .str "[DONE]" then .ok ({ st with finished := true }, []) else
  if (e.getObj "error").isSome then .error (Fail.inBand Chat.classify e) else
  let st := match e.getObj "usage" with
    | some u => { st.meter "usage" (.obj u) with usage := Chat.usage (objOf [("usage", .obj u)]) }
    | none => st
  match (e.getArr "choices").bind List.head? with
  | none => .ok (st, [])
  | some ch =>
    let st := match ch.getStr "finish_reason" with
      | some fr =>
        let why : Option (RefusalReason × Option String) :=
          if fr = "content_filter" then some (.policy, some "content_filter")
          else if (st.block "refusal").isSome then some (.policy, none) else none
        { st with stop := some (Chat.stopReason fr), refusal := why }
      | none => st
    match ch.field? "delta" with
    | none => .ok (st, [])
    | some d =>
      let thtx := match d.getArr "content" with
        | some cs => Chat.chunks cs
        | none => ("", (d.getStr "content").getD "")
      let str := fun (k : String) => (d.getStr k).getD ""
      let details := String.join (((d.getArr "reasoning_details").getD []).map fun j => "," ++ j.compact)
      chatTail1 st ch d thtx.1 thtx.2 str details

theorem chatCut_eq (st : St) (e : Json) : chatCut st e = chat st e := rfl


theorem chatTail3_ok (st : St) (ds1 ds2 : List Delta) (ch d : Json) (str : String → String)
    (h : callsOpen st.blocks ((d.getArr "tool_calls").getD []) = true) :
    ∃ r, chatTail3 st ds1 ds2 ch d str = .ok r := by
  unfold chatTail3
  dsimp only
  by_cases hr : str "refusal" = ""
  · simp only [hr, ite_true]
    obtain ⟨⟨s', ds3⟩, hf⟩ := callsFold_ok _ st [] h
    rw [hf]; exact ⟨_, rfl⟩
  · simp only [hr, ite_false]
    split
    · exact ⟨_, rfl⟩
    · rename_i heq
      exact absurd heq (callsFold_ne_none _ _ _ (callsOpen_mono (keysIn_setBlock st _) _ h))

theorem chatTail2_ok (st : St) (ds1 : List Delta) (ch d : Json) (tx : String) (str : String → String)
    (h : callsOpen st.blocks ((d.getArr "tool_calls").getD []) = true) :
    ∃ r, chatTail2 st ds1 ch d tx str = .ok r := by
  unfold chatTail2
  dsimp only
  split
  · exact chatTail3_ok _ _ _ _ _ _ (callsOpen_mono (keysIn_thinkText _ _) _ h)
  · exact chatTail3_ok _ _ _ _ _ _ (callsOpen_mono (keysIn_text _ _) _ h)

theorem chatTail1_ok (st : St) (ch d : Json) (th tx : String) (str : String → String) (details : String)
    (h : callsOpen st.blocks ((d.getArr "tool_calls").getD []) = true) :
    ∃ r, chatTail1 st ch d th tx str details = .ok r := by
  unfold chatTail1
  dsimp only
  split
  all_goals first
    | exact chatTail2_ok _ _ _ _ _ _ (callsOpen_mono (keysIn_reason _ _ _) _ h)
    | exact chatTail2_ok _ _ _ _ _ _ h

/-- A chat chunk that cannot fail: `[DONE]`, or a chunk without an error whose tool call fragments
all name a call already open (text, reasoning and argument deltas; `chatSafe_ok`). -/
def chatSafe (st : St) (e : Json) : Bool :=
  if e = .str "[DONE]" then true else
  if (e.getObj "error").isSome then false else
  match (e.getArr "choices").bind List.head? with
  | none => true
  | some ch =>
    match ch.field? "delta" with
    | none => true
    | some d => callsOpen st.blocks ((d.getArr "tool_calls").getD [])

theorem chatCut_ok (st : St) (e : Json) (h : chatSafe st e = true) : ∃ r, chatCut st e = .ok r := by
  unfold chatSafe at h
  unfold chatCut
  by_cases h1 : e = .str "[DONE]"
  · simp [h1]
  · simp only [h1, ite_false] at h ⊢
    by_cases h2 : (e.getObj "error").isSome = true
    · simp [h2] at h
    · simp only [h2, ite_false, Bool.false_eq_true] at h ⊢
      split at h
      · exact ⟨_, rfl⟩
      · rename_i ch hc
        split at h
        · exact ⟨_, rfl⟩
        · rename_i d hd
          refine chatTail1_ok _ ch d _ _ _ _ (callsOpen_mono ?_ _ h)
          split <;> split <;> exact keysIn_refl _

theorem chatSafe_ok (st : St) (e : Json) (h : chatSafe st e = true) : ∃ r, chat st e = .ok r := by
  rw [← chatCut_eq]; exact chatCut_ok st e h

/-! ## OpenAI Responses -/

/-- A Responses event that cannot fail: any event but the end events, `error` and
`response.output_item.done` (compared with what was shown), or any event once the response ended
(`respSafe_ok`). -/
def respSafe (st : St) (e : Json) : Bool :=
  st.finished || !(["response.completed", "response.incomplete", "response.failed", "error",
    "response.output_item.done"].contains
    ((e.getStr "type").getD ""))

theorem respSafe_ok (st : St) (e : Json) (h : respSafe st e = true) : ∃ r, responses st e = .ok r := by
  unfold responses
  by_cases hf : st.finished = true
  · rw [ite_eq_left hf]; exact ⟨_, rfl⟩
  · rw [ite_eq_right hf]
    unfold respSafe at h
    simp only [hf, Bool.false_or, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    dsimp only
    split
    all_goals first
      | exact ⟨_, rfl⟩
      | (split <;> (try split) <;> exact ⟨_, rfl⟩)
      | (rename_i heq; rw [heq] at h; simp at h)

/-! ## Gemini -/

/-- A Gemini chunk that cannot fail: without an error, and the parts of its first candidate read
(`gemSafe_ok`). -/
def gemSafe (e : Json) : Bool :=
  (e.field? "error").isNone &&
  match (e.field? "candidates").bind items? with
  | some (cand :: _) => (Gemini.candidatePartsR cand).isSome
  | _ => true

theorem gemSafe_ok (st : St) (e : Json) (h : gemSafe e = true) : ∃ r, gemini st e = .ok r := by
  unfold gemSafe at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  unfold gemini
  have h1' : ¬ (e.field? "error").isSome = true := by
    cases he : e.field? "error" <;> simp_all
  rw [ite_eq_right h1']
  dsimp only
  split
  · rename_i cand rest hc
    rw [hc] at h2
    simp only [Gemini.candidatePartsR_eq] at h2
    obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp h2
    rw [hps]
    dsimp only
    split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-! ## Anthropic -/

/-- The delta type block `b` with part `x` takes (`anthropicDelta`'s `want`). -/
def wantOf (b : OpenBlock) (x : Part) : String :=
  if b.toolIndex.isSome || b.sealed != "" then "input_json_delta"
  else match x.common with
    | .text _ => "text_delta"
    | .reasoning _ => "thinking_delta"
    | _ => ""

/-- `anthropicDelta` with the delta type its block takes given (proof only: `anthropicDelta_w`). -/
def anthropicDeltaW (st : St) (key : String) (b : OpenBlock) (want : String) (d : Json) : Step :=
  let bad : Step := .error (.malformed "content_block_delta")
  let ty := (d.getStr "type").getD ""
  if !["text_delta", "thinking_delta", "signature_delta", "input_json_delta"].contains ty then .ok (st, []) else
  if ty = "signature_delta" ∧ want = "thinking_delta" then
    match d.getStr "signature" with
    | some g => .ok (st.reseal key fun _ => g, [])
    | none => bad
  else if ty ≠ want then bad else
  match (d.getStr (if ty = "input_json_delta" then "partial_json" else if ty = "text_delta" then "text" else "thinking")) with
  | some s =>
    if ty = "text_delta" ∧ s ≠ "" ∧ st.textAfter b.position then .error (.malformed "a text delta out of order")
    else .ok (if ty = "input_json_delta" then st.args key s else st.grow key s)
  | none => bad

theorem anthropicDelta_w (st : St) (key : String) (b : OpenBlock) (x : Part) (d : Json) :
    anthropicDelta st key b x d = anthropicDeltaW st key b (wantOf b x) d := rfl

/-- `anthropicDelta`'s checks, without what it changes. -/
def deltaSafe (st : St) (b : OpenBlock) (want : String) (d : Json) : Bool :=
  let ty := (d.getStr "type").getD ""
  if !["text_delta", "thinking_delta", "signature_delta", "input_json_delta"].contains ty then true else
  if ty = "signature_delta" ∧ want = "thinking_delta" then (d.getStr "signature").isSome
  else if ty ≠ want then false else
  match d.getStr (if ty = "input_json_delta" then "partial_json" else if ty = "text_delta" then "text" else "thinking") with
  | some s => !(Decidable.decide (ty = "text_delta" ∧ s ≠ "" ∧ st.textAfterR b.position = true))
  | none => false

theorem deltaSafe_ok (st : St) (key : String) (b : OpenBlock) (want : String) (d : Json)
    (h : deltaSafe st b want d = true) : ∃ r, anthropicDeltaW st key b want d = .ok r := by
  unfold deltaSafe at h
  unfold anthropicDeltaW
  simp only [StreamState.textAfterR_eq] at h
  dsimp only at h ⊢
  generalize (d.getStr "type").getD "" = ty at h ⊢
  by_cases c1 : (!["text_delta", "thinking_delta", "signature_delta", "input_json_delta"].contains ty) = true
  · rw [ite_eq_left c1]; exact ⟨_, rfl⟩
  · rw [ite_eq_right c1] at h ⊢
    by_cases c2 : ty = "signature_delta" ∧ want = "thinking_delta"
    · rw [ite_eq_left c2] at h ⊢
      cases hg : d.getStr "signature" with
      | none => rw [hg] at h; simp at h
      | some g => exact ⟨_, rfl⟩
    · rw [ite_eq_right c2] at h ⊢
      by_cases c3 : ty ≠ want
      · rw [ite_eq_left c3] at h; simp at h
      · rw [ite_eq_right c3] at h ⊢
        cases hs : d.getStr (if ty = "input_json_delta" then "partial_json" else if ty = "text_delta" then "text" else "thinking") with
        | none => rw [hs] at h; simp at h
        | some s =>
          rw [hs] at h
          simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h
          dsimp only
          rw [ite_eq_right h]
          exact ⟨_, rfl⟩

/-- An Anthropic event that cannot fail: a content_block_delta of an open block that passes
`anthropicDelta`'s checks; a content_block_start of the next block, whose block reads; a
content_block_stop (`anthSafe_ok`). -/
def anthSafe (st : St) (e : Json) : Bool :=
  match e.getStr "type" with
  | some "content_block_delta" =>
    match e.getNat "index", e.field? "delta" with
    | some i, some d =>
      match st.block (toString i) with
      | some b =>
        match st.parts[b.position]? with
        | some sp => deltaSafe st b (wantOf b sp.shape) d
        | none => false
      | none => false
    | _, _ => false
  | some "content_block_start" =>
    match e.getNat "index", (e.field? "content_block").bind Anthropic.responseBlock with
    | some i, some _ => i == st.opened
    | _, _ => false
  | some "content_block_stop" => true
  | _ => false

theorem anthSafe_ok (st : St) (e : Json) (h : anthSafe st e = true) : ∃ r, anthropic st e = .ok r := by
  rw [← anthropicR_eq]
  unfold anthSafe at h
  split at h
  · rename_i ht
    unfold anthropicR
    split <;> (try (rename_i heq; rw [ht] at heq; simp at heq; done)) <;> (try exact ⟨_, rfl⟩)
    · split at h
      · rename_i i d hi hd
        rw [hi, hd]
        dsimp only
        split at h
        · rename_i b hb
          rw [hb]
          dsimp only
          unfold deltaAt
          split at h
          · rename_i sp hsp
            rw [hsp]
            dsimp only
            rw [anthropicDeltaR_eq, anthropicDelta_w]
            exact deltaSafe_ok _ _ _ _ _ h
          · simp at h
        · simp at h
      · simp at h
  · rename_i ht
    unfold anthropicR
    split <;> (try (rename_i heq; rw [ht] at heq; simp at heq; done)) <;> (try exact ⟨_, rfl⟩)
    · split at h
      · rename_i i b hi hb
        rw [hi, hb]
        dsimp only
        have hio : i = st.opened := by simpa using h
        simp only [hio, ite_true]
        exact ⟨_, rfl⟩
      · simp at h
  · rename_i ht
    unfold anthropicR
    split <;> (try (rename_i heq; rw [ht] at heq; simp at heq; done)) <;> (try exact ⟨_, rfl⟩)
    · split <;> exact ⟨_, rfl⟩
  · simp at h

/-! ## Every module -/

/-- An event that cannot fail on the state after its unit (`safe_ok`). -/
def safe (st : St) (e : Json) : Bool :=
  match st.setup.profile.module with
  | .anthropic _ => anthSafe st e
  | .gemini _ => gemSafe e
  | .responses _ => respSafe st e
  | .chat _ _ | .mistral => chatSafe st e
  | _ => false

theorem safe_ok (st : St) (e : Json) (h : safe st e = true) : ∃ r, eventR st e = .ok r := by
  rw [eventR_eq]
  unfold safe at h
  unfold event
  cases hm : st.setup.profile.module <;> simp only [hm, Bool.false_eq_true] at h ⊢
  all_goals first
    | exact anthSafe_ok st e h
    | exact gemSafe_ok st e h
    | exact respSafe_ok st e h
    | exact chatSafe_ok st e h

end Spec.Stream
