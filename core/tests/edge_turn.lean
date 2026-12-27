import Impl
import Impl.Edge.Stream
/-
What a client reads of a conversation the gateway keeps, and what is stored of it
(Impl/Edge/Turn.lean), on whole streams.
-/
open Spec Spec.Edge Impl.Edge

def feedAll (k : Keep) (kind : Kind) (evs : List String) : Option (Impl.Edge.Turn × String) :=
  evs.foldlM (fun (t, out) ev => do
    let (t, e) ← t.event k kind Impl.readJson ev
    pure (t, out ++ e.getD "")) ({}, "")

def said (j : String) : Json := (Impl.readJson j).getD .null

def stateText : String :=
  "{\"parts\":[{\"type\":\"reasoning\",\"text\":\"final\",\"seal\":{\"account\":\"scope:a\",\"payload\":\"secret\",\"prefix_hash\":\"hash\"}},{\"type\":\"tool_call\",\"arguments\":{\"z\":9007199254740993,\"a\":2}}],\"route\":\"opaque\",\"future\":true}"

def replayed : List String :=
  ["{\"choices\":[{\"delta\":{\"role\":\"assistant\",\"reasoning\":\"foo\",\"reasoning_content\":\"foo\"}}]}",
   "{\"choices\":[{\"delta\":{\"reasoning\":\"bar\"}}]}",
   "{\"choices\":[{\"delta\":{\"tool_calls\":[{\"index\":0,\"id\":\"c\",\"type\":\"function\",\"function\":{\"name\":\"f\",\"arguments\":\"{\\\"z\\\":1,\"}}]}}]}",
   "{\"choices\":[{\"delta\":{\"tool_calls\":[{\"index\":0,\"function\":{\"arguments\":\" \\\"a\\\":2}\"}}]}}]}",
   "{\"choices\":[{\"delta\":{\"provant\":" ++ stateText ++ "}}]}",
   "{\"choices\":[{\"delta\":{},\"finish_reason\":\"tool_calls\"}]}", "[DONE]"]

def replay : Keep := { id := "local", account := "a", replay := true, aloud := true }

-- The client reads the reasoning's text under both names and none of its seal; the state is stored
-- beside the message, as it was, and the message as the client will send it back.
#guard (feedAll replay .chat replayed).any fun (t, out) =>
  t.done && !out.contains "secret" && !out.contains "final" && !out.contains "provant" &&
  out.contains "\"reasoning_content\":\"foo\"" && out.contains "\"reasoning\":\"bar\"" &&
  t.saved.any fun s =>
    (s.block.map canon) == some (canon (said stateText)) && (get "provant" s.answer).isNone &&
    getStr "reasoning_content" s.answer == "foobar" && get "content" s.answer == some .null &&
    (get "tool_calls" s.answer).any fun c =>
      canon c == canon (said "[{\"id\":\"c\",\"type\":\"function\",\"function\":{\"name\":\"f\",\"arguments\":\"{\\\"z\\\":1, \\\"a\\\":2}\"}}]")

-- A seal of another account is not stored, and the stream does not end well.
#guard (feedAll { replay with account := "b" } .chat replayed).isNone
-- Nor does one with two blocks, one whose reasoning has two texts, or one that goes on after its end.
#guard (feedAll replay .chat (replayed.take 5 ++ replayed.drop 4)).isNone
#guard (feedAll replay .chat ["{\"choices\":[{\"delta\":{\"reasoning\":\"a\",\"reasoning_content\":\"b\"}}]}"]).isNone
#guard (feedAll replay .chat (replayed ++ ["[DONE]"])).isNone
#guard (feedAll replay .chat ["{\"choices\":[{\"delta\":{\"content\":\"x\"}}]}", "[DONE]"]).isNone
#guard (feedAll replay .chat ["{\"error\":{\"message\":\"x\"}}"]).isNone

def plain : Keep := { id := "local", account := "a" }

def pieces : List String :=
  ["{\"choices\":[{\"delta\":{\"role\":\"assistant\",\"reasoning\":\"hidden\",\"content\":\"one\"}}]}",
   "{\"choices\":[{\"delta\":{\"content\":\"two\",\"tool_calls\":[{\"index\":0,\"id\":\"c\",\"function\":{\"name\":\"f\",\"arguments\":\"{\"}}]}}]}",
   "{\"choices\":[{\"delta\":{\"tool_calls\":[{\"index\":0,\"function\":{\"arguments\":\"}\"}}],\"provant\":{\"route\":\"hidden\",\"parts\":[]}}}]}",
   "{\"choices\":[{\"delta\":{},\"finish_reason\":\"tool_calls\"}]}", "{\"choices\":[],\"usage\":{}}", "[DONE]"]

-- Without a replay the reasoning is not shown, and the state is stored in the message.
#guard (feedAll plain .chat pieces).any fun (t, out) =>
  ["one", "two", "finish_reason", "usage", "[DONE]", "\"id\":\"local\""].all (out.contains ·) &&
  !out.contains "hidden" && !out.contains "provant" &&
  t.saved.any fun s => s.block.isNone && getStr "content" s.answer == "onetwo" &&
    ((within "provant" s.answer).map (getStr "route")) == some "hidden"
-- Nothing is stored before the end.
#guard (List.range 6).all fun n => (feedAll plain .chat (pieces.take n)).any fun (t, _) => t.saved.isNone

def responses : List String :=
  ["{\"type\":\"response.created\",\"response\":{\"id\":\"far\",\"output\":[]}}",
   "{\"type\":\"response.output_item.added\",\"item\":{\"type\":\"reasoning\",\"summary\":[]}}",
   "{\"type\":\"response.output_text.delta\",\"delta\":\"hi\"}",
   "{\"type\":\"response.completed\",\"response\":{\"id\":\"far\",\"output\":[{\"type\":\"reasoning\",\"encrypted_content\":\"provant:{\\\"parts\\\":[],\\\"route\\\":\\\"hidden\\\"}\"},{\"type\":\"message\",\"role\":\"assistant\",\"content\":[{\"type\":\"output_text\",\"text\":\"hi\"}]}]}}"]

-- A Responses stream: no reasoning, the turn's id, and the block of its reasoning item stored.
#guard (feedAll plain .responses responses).any fun (t, out) =>
  t.done && !out.contains "hidden" && !out.contains "\"far\"" && out.contains "\"local\"" && !out.contains "reasoning" &&
  t.saved.any fun s => getStr "content" s.answer == "hi" && ((within "provant" s.answer).map (getStr "route")) == some "hidden"

-- A whole answer: the reasoning's text and its state part, a tool's own arguments stay as they are.
#guard (kept replay (said ("{\"id\":\"x\",\"choices\":[{\"message\":{\"role\":\"assistant\",\"content\":\"hi\",\"provant\":" ++ stateText ++ "}}]}"))).any
  fun (shown, saved) =>
    let text := canon shown
    !text.contains "secret" && text.contains "\"reasoning\":\"final\"" && text.contains "\"id\":\"local\"" &&
    saved.any fun s => s.block.isSome && getStr "reasoning_content" s.answer == "final"
#guard canon (strip (said "{\"input\":[{\"type\":\"function_call\",\"arguments\":\"{\\\"signature\\\":1}\",\"name\":\"f\"},{\"type\":\"thinking\"}]}")) ==
  "{\"input\":[{\"arguments\":\"{\\\"signature\\\":1}\",\"name\":\"f\",\"type\":\"function_call\"}]}"
