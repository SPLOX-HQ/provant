import Spec
/-
The Responses API to chat targets: `responsesRead` and `responsesReply` are the specification's own
functions (Spec/ResponsesApi.lean); the lists they number with `Spec.indexed` are numbered by the
loop of Impl/Prim/Wire.lean in the binary (`indexedR`, through Impl/Mirror).

Contract: `readF_eq` (`readF = Spec.ResponsesApi.read`), `replyF_eq`
(`replyF = Spec.ResponsesApi.reply`).
-/
namespace Impl.ResponsesApi
open Spec

/-- `responsesRead`'s reading. -/
def readF (j : Json) : Spec.ResponsesApi.E Json := Spec.ResponsesApi.read j

theorem readF_eq (j : Json) : readF j = Spec.ResponsesApi.read j := rfl

/-- `responsesReply`'s writing. -/
def replyF (r : HttpReply) : HttpReply := Spec.ResponsesApi.reply r

theorem replyF_eq (r : HttpReply) : replyF r = Spec.ResponsesApi.reply r := rfl

end Impl.ResponsesApi
