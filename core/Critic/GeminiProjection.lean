import Spec.Gemini

/-! Checks of the shared generateContent projection. This file does not depend on
Critic/Holds.lean. -/
namespace Critic.GeminiProjection
open Spec Spec.Gemini
set_option maxHeartbeats 800000

/-- Appending an arbitrary multipart instruction to an open user keeps every part
(including signatures), with all previous wrappers before the new ones. -/
theorem append_parts (out : List Content) (ps pending more : List GPart) (n : Nat) :
    let p : Placement := ⟨n, out, some ps.reverse, pending⟩
    (p.push ⟨.system none, more⟩).bind Placement.close =
      .ok (⟨.user, ps ++ (pending.reverse ++ more)⟩ :: out) := by
  change (Except.ok (⟨.user, ((more.reverse ++ pending) ++ ps.reverse).reverse⟩ :: out) :
    Except Reject (List Content)) = _
  simp only [List.reverse_append, List.reverse_reverse]

private def text (s : String) : GPart := ⟨.text s, false, none⟩
private def tag (s : String) : GPart := text ("<system>" ++ s ++ "</system>")
private def ins (s : String) : Turn := ⟨.system none, [⟨.text s, none, false⟩]⟩
private def u : Turn := ⟨.user, [⟨.text "q", none, false⟩]⟩
private def a : Turn := ⟨.assistant, [⟨.text "a", none, false⟩]⟩

/-- Observe the indices passed to the actual part encoder, including the user at 4,
not 2. A new prefix and an existing suffix can coexist on that same user. -/
theorem around (s t v : String) (signedPart : GPart) :
    let ts := [(0,u), (1,a), (2,ins s), (3,ins t), (4,u), (5,ins v)]
    project (fun n => ts.lookup n) (fun k _ => match k with
      | 0 => pure [text "q"]
      | 1 => pure [signedPart]
      | 4 => pure [text "next"]
      | _ => invalid "unexpected index" none) ts =
      .ok [⟨.user, [text "q"]⟩, ⟨.assistant, [signedPart]⟩,
           ⟨.user, [tag s, tag t, text "next", tag v]⟩] := by rfl

/-- A function response goes before pending wrappers, never after them. -/
theorem tool (s name : String) (body : Json.Members) (id : Option String) :
    let response : GPart := ⟨.response name body id, false, none⟩
    let p : Placement := { pendingRev := [tag s] }
    (p.push ⟨.user, [response]⟩).bind Placement.close =
      .ok [⟨.user, [response, tag s]⟩] := by rfl

private def refuses (ts : List (Nat × Turn)) : Bool :=
  match project (fun n => ts.lookup n) (fun _ _ => pure [text "x"]) ts with
  | .error e => e.unsupported
  | .ok _ => false

theorem failClosed (s : String) :
    refuses [(0,u), (2,ins s)] = true ∧
    refuses [(0,u), (1,a), (2,ins s), (3,a), (4,u)] = true ∧
    refuses [(0,u), (1,a), (2,{ ins s with role := .system (some .nextUserMessage) }), (3,u)] = true ∧
    refuses [(0,u), (1,⟨.system none, [⟨.text s, none, false⟩, ⟨.artifact, none, false⟩]⟩)] = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Critic.GeminiProjection
