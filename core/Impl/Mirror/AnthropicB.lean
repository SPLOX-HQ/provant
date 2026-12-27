import Spec
import Impl.Prim.Types
import Impl.Prim.Json
import Impl.Mirror.JsonB
import Impl.Prim.Sha256
import Impl.Mirror.Sha256B
import Impl.Prim.Seal
import Impl.Mirror.SealB
import Impl.Mirror.Errors
import Impl.Prim.Errors
import Impl.Mirror.ErrorsB
import Impl.Mirror.Wire
import Impl.Prim.Wire
import Impl.Mirror.WireB
import Impl.Prim.Anthropic
import Impl.Mirror.Anthropic

/-
Impl.Mirror.AnthropicB: the definitions of Spec.Anthropic that reach a recursion whose depth grows
with the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the
loops themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal.
Maintained by hand: a change of `f` needs the same change here, and the proof fails until it is
made.

`assembleR` is more than a copy: it folds the events over `AccA`, the accumulator with its blocks in
an array (`stepA`): the accumulator is taken apart first, so that its array is not shared; a block is
pushed and a delta changes its block in place (`updArr`, Impl/Prim/Anthropic.lean, with `deltaOk`:
where `delta` succeeds, read without changing the block), where `stepR` appends a block to the list
(`++ [_]`) and walks to the changed one, both as long as the blocks so far. The array is made a list
once at the end. `stepA_of`: `stepA` is `stepR` on the array of the list; `assembleR_eq` follows from
it.
-/

namespace Spec.Anthropic

open Json

def stepR (m : Module) (a : _root_.Spec.Anthropic.Acc) (e : Json) : Except Fail _root_.Spec.Anthropic.Acc :=
  match e.getStr "type" with
  | some "error" => .error (Fail.inBand classifyR e)
  | some "message_start" => .ok { a with usage := addUsageR a.usage (e.path ["message", "usage"]) }
  | some "content_block_start" =>
    match e.getNat "index", (e.field? "content_block").bind responseBlock with
    | some i, some b =>
      if i = a.blocks.length then .ok { a with blocks := a.blocks ++ [(b, "")] }
      else .error (.malformed "a content block out of order")
    | _, _ => .error (.malformed "content_block_start")
  | some "content_block_delta" =>
    match e.getNat "index", e.field? "delta" with
    | some i, some d =>
      match updateAtR (delta d) a.blocks i with
      | some bs => .ok { a with blocks := bs }
      | none => .error (.malformed "content_block_delta")
    | _, _ => .error (.malformed "content_block_delta")
  | some "message_delta" =>
    let a := { a with usage := addUsageR a.usage (e.field? "usage") }
    match (e.field? "delta").bind (·.getStr "stop_reason") with
    | some r => .ok { a with stop := some r, details := (e.path ["delta", "stop_details"]).or a.details }
    | none => .ok a
  | some "message_stop" => .ok { a with stopped := true }
  | _ => .ok a

theorem stepR_eq : @_root_.Spec.Anthropic.stepR = @_root_.Spec.Anthropic.step := by
  first
  | (delta _root_.Spec.Anthropic.stepR; (try simp only [Spec.Anthropic.addUsageR_eq, Spec.Anthropic.classifyR_eq, Spec.Anthropic.updateAtR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.stepR _root_.Spec.Anthropic.step; (try simp only [Spec.Anthropic.addUsageR_eq, Spec.Anthropic.classifyR_eq, Spec.Anthropic.updateAtR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.stepR _root_.Spec.Anthropic.stepR._f _root_.Spec.Anthropic.step _root_.Spec.Anthropic.step._f; (try simp only [Spec.Anthropic.addUsageR_eq, Spec.Anthropic.classifyR_eq, Spec.Anthropic.updateAtR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.stepR _root_.Spec.Anthropic.stepR._unary _root_.Spec.Anthropic.step _root_.Spec.Anthropic.step._unary; (try simp only [Spec.Anthropic.addUsageR_eq, Spec.Anthropic.classifyR_eq, Spec.Anthropic.updateAtR_eq]); (try rfl); done)

/-- Where `delta d` succeeds (`deltaOk_eq`), read from the block's kind and `d` alone. -/
def deltaOk (d : Json) : Block × String → Bool
  | (.text _, _) => match d.getStr "type" with
    | some "text_delta" => (d.getStr "text").isSome
    | some "thinking_delta" | some "signature_delta" | some "input_json_delta" => false
    | _ => true
  | (.thinking _ _, _) => match d.getStr "type" with
    | some "thinking_delta" => (d.getStr "thinking").isSome
    | some "signature_delta" => (d.getStr "signature").isSome
    | some "text_delta" | some "input_json_delta" => false
    | _ => true
  | (.toolUse _ _ _, _) => match d.getStr "type" with
    | some "input_json_delta" => (d.getStr "partial_json").isSome
    | some "text_delta" | some "thinking_delta" | some "signature_delta" => false
    | _ => true
  | (.raw _, _) => match d.getStr "type" with
    | some "input_json_delta" => (d.getStr "partial_json").isSome
    | some "text_delta" | some "thinking_delta" | some "signature_delta" => false
    | _ => true
  | (_, _) => match d.getStr "type" with
    | some "text_delta" | some "thinking_delta" | some "signature_delta" | some "input_json_delta" => false
    | _ => true

theorem deltaOk_eq (d : Json) (b : Block × String) : deltaOk d b = (delta d b).isSome := by
  obtain ⟨blk, x⟩ := b
  cases blk <;> simp only [deltaOk, delta] <;> split <;> simp_all <;> (try split) <;> simp_all

/-- `Acc` with its blocks in an array. -/
structure AccA where
  blocks : Array (Block × String)
  stop : Option String
  details : Option Json
  usage : Json
  stopped : Bool

def AccA.of (a : Acc) : AccA := ⟨a.blocks.toArray, a.stop, a.details, a.usage, a.stopped⟩

def AccA.toAcc (a : AccA) : Acc := ⟨a.blocks.toList, a.stop, a.details, a.usage, a.stopped⟩

theorem AccA.toAcc_of (a : Acc) : (AccA.of a).toAcc = a := rfl

/-- `stepR` on `AccA`: the accumulator taken apart first, so that its array of blocks is not
shared, and is pushed to and changed in place. -/
def stepA (_m : Module) (a : AccA) (e : Json) : Except Fail AccA :=
  match a with
  | ⟨blocks, stop, details, usage, stopped⟩ =>
    match e.getStr "type" with
    | some "error" => .error (Fail.inBand classifyR e)
    | some "message_start" => .ok ⟨blocks, stop, details, addUsageR usage (e.path ["message", "usage"]), stopped⟩
    | some "content_block_start" =>
      match e.getNat "index", (e.field? "content_block").bind responseBlock with
      | some i, some b =>
        if i = blocks.size then .ok ⟨blocks.push (b, ""), stop, details, usage, stopped⟩
        else .error (.malformed "a content block out of order")
      | _, _ => .error (.malformed "content_block_start")
    | some "content_block_delta" =>
      match e.getNat "index", e.field? "delta" with
      | some i, some d =>
        match updArr (deltaOk d) (delta d) (.text "", "") blocks i with
        | some bs => .ok ⟨bs, stop, details, usage, stopped⟩
        | none => .error (.malformed "content_block_delta")
      | _, _ => .error (.malformed "content_block_delta")
    | some "message_delta" =>
      let usage := addUsageR usage (e.field? "usage")
      match (e.field? "delta").bind (·.getStr "stop_reason") with
      | some r => .ok ⟨blocks, some r, (e.path ["delta", "stop_details"]).or details, usage, stopped⟩
      | none => .ok ⟨blocks, stop, details, usage, stopped⟩
    | some "message_stop" => .ok ⟨blocks, stop, details, usage, true⟩
    | _ => .ok ⟨blocks, stop, details, usage, stopped⟩

theorem stepA_of (m : Module) (a : Acc) (e : Json) :
    stepA m (AccA.of a) e = AccA.of <$> stepR m a e := by
  obtain ⟨blocks, stop, details, usage, stopped⟩ := a
  simp only [stepA, stepR, AccA.of]
  generalize e.getStr "type" = t
  rcases t with _ | t
  · rfl
  by_cases h1 : t = "error"
  · subst h1; rfl
  by_cases h2 : t = "message_start"
  · subst h2; rfl
  by_cases h3 : t = "content_block_start"
  · subst h3
    simp only []
    generalize e.getNat "index" = x
    generalize (e.field? "content_block").bind responseBlock = y
    rcases x with _ | i <;> rcases y with _ | b
    · rfl
    · rfl
    · rfl
    · simp only [List.size_toArray]
      split
      · simp only [List.push_toArray]
        rfl
      · rfl
  by_cases h4 : t = "content_block_delta"
  · subst h4
    simp only []
    generalize e.getNat "index" = x
    generalize e.field? "delta" = y
    rcases x with _ | i <;> rcases y with _ | d
    · rfl
    · rfl
    · rfl
    · simp only [updArr_toArray (deltaOk d) (delta d) _ (deltaOk_eq d), updateAtR_eq]
      cases updateAt (delta d) blocks i <;> rfl
  by_cases h5 : t = "message_delta"
  · subst h5
    simp only []
    generalize (e.field? "delta").bind (·.getStr "stop_reason") = y
    rcases y with _ | r <;> rfl
  by_cases h6 : t = "message_stop"
  · subst h6; rfl
  · split <;> (try (simp_all; done)) <;> (try split) <;> (try (simp_all; done)) <;> rfl

theorem foldA_of (m : Module) : ∀ (es : List Json) (a : Acc),
    es.foldlM (stepA m) (AccA.of a) = AccA.of <$> es.foldlM (stepR m) a
  | [], _ => rfl
  | e :: es, a => by
    simp only [List.foldlM_cons, stepA_of]
    cases stepR m a e with
    | error _ => rfl
    | ok a' => exact foldA_of m es a'

theorem foldA_eq (m : Module) (es : List Json) (a : Acc) :
    AccA.toAcc <$> es.foldlM (stepA m) (AccA.of a) = es.foldlM (stepR m) a := by
  rw [foldA_of, Functor.map_map]
  exact (congrArg (· <$> es.foldlM (stepR m) a)
    (funext AccA.toAcc_of : (fun x => (AccA.of x).toAcc) = id)).trans (id_map _)

def assembleR (m : Module) (events : List Json) : Except Fail Json := do
  let a ← AccA.toAcc <$> events.foldlM (stepA m) ⟨#[], none, none, objOfR [], false⟩
  if !a.stopped then .error .interrupted else
  if a.stop = some "refusal" then
    pure (objOfR ([("content", arrOfR []), ("stop_reason", .str "refusal")]
      ++ (match a.details with | some d => [("stop_details", d)] | none => [])))
  else
  pure (objOfR [("content", arrOfR ((a.blocks.map _root_.Spec.Anthropic.finishR).map (blockJsonR · false))),
    ("stop_reason", (a.stop.map Json.str).getD .null), ("usage", a.usage)])

/-- The fold over `AccA` is the fold over `Acc` (`foldA_eq`). -/
theorem assembleR_eq : @_root_.Spec.Anthropic.assembleR = @_root_.Spec.Anthropic.assemble := by
  funext m events
  have h := foldA_eq m events ⟨[], none, none, objOfR [], false⟩
  simp only [assembleR, assemble]
  rw [show (⟨#[], none, none, objOfR [], false⟩ : AccA) = AccA.of ⟨[], none, none, objOfR [], false⟩
    from rfl, h]
  simp only [Spec.Anthropic.blockJsonR_eq, Spec.Anthropic.finishR_eq, Spec.Anthropic.stepR_eq,
    Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]
  rfl

def wireR : Wire := { encode := _root_.Spec.Anthropic.encodeR, decode := _root_.Spec.Anthropic.decodeR, events := eventsR, assemble := assembleR, classify := classifyR, idOk }

theorem wireR_eq : @_root_.Spec.Anthropic.wireR = @_root_.Spec.Anthropic.wire := by
  first
  | (delta _root_.Spec.Anthropic.wireR; (try simp only [Spec.Anthropic.assembleR_eq, Spec.Anthropic.classifyR_eq, Spec.Anthropic.decodeR_eq, Spec.Anthropic.encodeR_eq, Spec.Anthropic.eventsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.wireR _root_.Spec.Anthropic.wire; (try simp only [Spec.Anthropic.assembleR_eq, Spec.Anthropic.classifyR_eq, Spec.Anthropic.decodeR_eq, Spec.Anthropic.encodeR_eq, Spec.Anthropic.eventsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.wireR _root_.Spec.Anthropic.wireR._f _root_.Spec.Anthropic.wire _root_.Spec.Anthropic.wire._f; (try simp only [Spec.Anthropic.assembleR_eq, Spec.Anthropic.classifyR_eq, Spec.Anthropic.decodeR_eq, Spec.Anthropic.encodeR_eq, Spec.Anthropic.eventsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.wireR _root_.Spec.Anthropic.wireR._unary _root_.Spec.Anthropic.wire _root_.Spec.Anthropic.wire._unary; (try simp only [Spec.Anthropic.assembleR_eq, Spec.Anthropic.classifyR_eq, Spec.Anthropic.decodeR_eq, Spec.Anthropic.encodeR_eq, Spec.Anthropic.eventsR_eq]); (try rfl); done)

end Spec.Anthropic
