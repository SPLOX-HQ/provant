import Spec
import Critic.Claims

/-! Read-back through a client which retains the plain fields but not the private block. -/
namespace Critic.History
open Spec

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private theorem get_mem (k : String) : ∀ ms, findM k ms = ms.get? k
  | .nil => rfl
  | .cons a b xs => by simp [findM, Json.Members.get?, get_mem k xs]

private theorem lookup (j : Json) (k : String) : get j k = j.field? k := by
  cases j <;> simp [get, Json.field?, get_mem]

private theorem elems : ∀ xs, itemsList xs = Json.Items.toList xs
  | .nil => rfl
  | .cons a xs => by simp [itemsList, Json.Items.toList, elems xs]

private theorem members (r : Option String) : ∀ ms : Json.Members,
    (ms.toList.all fun x => Client.historyKey r x.1 x.2) = true → historyMembers r ms
  | .nil, _ => trivial
  | .cons k v rest, h => by
    simp only [Json.Members.toList, List.all_cons, Bool.and_eq_true] at h
    exact ⟨h.1, members r rest h.2⟩

private theorem chat_iff (p : Profile) (j : Json) (o : Obs) :
    Spec.spec (.chat p j) o ↔ o = answer (.chat p j) := by
  unfold Spec.spec Spec.Unestimated
  constructor
  · intro h; exact h.1 (fun _ e => by cases e)
  · intro h; exact ⟨fun _ => h, fun _ _ _ e => by cases e⟩

theorem accounted : HistoryAccounted Spec.spec := by
  intro p j r xs h hx m hm ms he
  have hw : ((j.getArr "messages").getD []).all Client.historyMessage = true := by
    rw [chat_iff] at h
    by_cases hn : ((j.getArr "messages").getD []).all Client.historyMessage = true
    · exact hn
    · simp [answer, readClient, Client.request, hn, Client.bad] at h
  rw [lookup] at hx
  simp only [Json.getArr, hx, Option.bind_some, Json.items?, Option.getD_some] at hw
  rw [elems] at hm
  have ok := List.all_eq_true.mp hw m hm
  have hs : historyMembers (m.getStr "role") ms := by subst m; exact members _ _ ok
  rw [lookup]; unfold Json.getStr at hs
  cases hr : m.field? "role" with
  | none => rw [hr] at hs; exact hs
  | some v => rw [hr] at hs; cases v <;> exact hs

-- The messages used by the existing unbounded stream and tool-argument proofs all respect the gate.
theorem user_ok (s : String) : Client.historyMessage (umsg s) = true := by rfl

theorem message_ok (t : Turn) : Client.historyMessage (Client.message t) = true := by
  simp only [Client.message]
  split <;> split <;> rfl

theorem message_args (t : Turn) (args : List String) :
    Client.historyMessage (withArgs (Client.message t) args) = true := by
  simp only [Client.message]
  split <;> split <;> rfl

theorem acc_ok (a : Acc) : Client.historyMessage (accMsg a) = true := by
  unfold accMsg
  split <;> split <;> cases a.provant <;> rfl

theorem acc_args (a : Acc) (args : List String) :
    Client.historyMessage (withArgs (accMsg a) args) = true := by
  unfold accMsg
  split <;> split <;> cases a.provant <;> rfl

/-- The fallback after an SDK loses the private block never issues a new seal. -/
theorem unsigned_pair (i : Nat) (r : String) (h : r ≠ "") :
    Client.unsigned i (some (.str r)) (some (.str r)) = .ok [⟨.reasoning r, none, false⟩] := by
  simp [Client.unsigned, h]

private def turns (r : String) : Conversation :=
  ⟨[], [], [⟨.user, [⟨.text "q",none,false⟩]⟩,
    ⟨.assistant,[⟨.reasoning r,none,false⟩,⟨.text "a",none,false⟩]⟩,
    ⟨.user,[⟨.text "more",none,false⟩]⟩]⟩

private def cfg : Settings := ⟨.none, .auto, some 100, false, true, false, false, none, none, [], none, false,
  none, none, none, none, none, none, none, none⟩

private theorem read_plain (r : String) (hn : r ≠ "") (fs : List (String × Json))
    (hf : fs ∈ [[("reasoning", str r)], [("reasoning_content", str r)],
      [("reasoning_content", str r), ("reasoning", str r)]]) :
    Client.request (plainReq fs) = .ok ("gpt", turns r, none, cfg, [0,1,2]) := by
  have one : Client.unsigned 1 none (some (.str r)) = .ok [⟨.reasoning r, none, false⟩] := by
    simp [Client.unsigned, hn]
  have two : Client.unsigned 1 (some (.str r)) none = .ok [⟨.reasoning r, none, false⟩] := by
    simp [Client.unsigned, hn]
  have both := unsigned_pair 1 r hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · have h : Client.assistantParts 1 (obj [("role", str "assistant"), ("content", str "a"), ("reasoning", str r)]) =
        .ok [⟨.reasoning r,none,false⟩,⟨.text "a",none,false⟩] := by
      change (do let rs ← Client.unsigned 1 none (some (.str r)); pure (rs ++ [txt "a"] ++ [])) = _
      rw [one]; rfl
    exact read_one _ h rfl rfl
  · have h : Client.assistantParts 1 (obj [("role", str "assistant"), ("content", str "a"), ("reasoning_content", str r)]) =
        .ok [⟨.reasoning r,none,false⟩,⟨.text "a",none,false⟩] := by
      change (do let rs ← Client.unsigned 1 (some (.str r)) none; pure (rs ++ [txt "a"] ++ [])) = _
      rw [two]; rfl
    exact read_one _ h rfl rfl
  · have h : Client.assistantParts 1 (obj [("role", str "assistant"), ("content", str "a"), ("reasoning_content", str r), ("reasoning", str r)]) =
        .ok [⟨.reasoning r,none,false⟩,⟨.text "a",none,false⟩] := by
      change (do let rs ← Client.unsigned 1 (some (.str r)) (some (.str r)); pure (rs ++ [txt "a"] ++ [])) = _
      rw [both]; rfl
    exact read_one _ h rfl rfl
where
  read_one (m : Json) (h : Client.assistantParts 1 m = .ok [⟨.reasoning r,none,false⟩,⟨.text "a",none,false⟩])
      (hr : m.getStr "role" = some "assistant") (hok : Client.historyMessage m = true) :
      Client.request (sysMs [msg "user" "q",m,msg "user" "more"]) = .ok ("gpt", turns r, none, cfg, [0,1,2]) := by
    let t : Turn := ⟨.assistant, [⟨.reasoning r,none,false⟩,txt "a"]⟩
    have hc : Client.conversation [msg "user" "q",m,msg "user" "more"] =
        .ok ([], [(userText "q",0),(t,1),(userText "more",2)]) := by
      have hm : Client.turnOf 1 m = .ok (some (false, t)) := by
        simp only [Client.turnOf, hr, h]; rfl
      simp only [Client.conversation, show Client.isSystem (msg "user" "q") = false from rfl, Bool.false_eq_true,
        ite_false, pure, Except.pure, bind, Except.bind, indexed, List.mapM_cons, hm]
      rfl
    have ok : ([(msg "user" "q"),m,msg "user" "more"]).all Client.historyMessage = true := by
      rw [List.all_cons, List.all_cons, hok]; rfl
    have gate : (((sysMs [msg "user" "q",m,msg "user" "more"]).getArr "messages").getD []).all Client.historyMessage = true := ok
    simp only [Client.request, gate, ite_true]
    let next : (List Part × List (Turn × Nat)) → Client.R (String × Conversation × Option Effort × Settings × List Nat) :=
      fun x => pure ("gpt", ⟨x.1, [], x.2.map Prod.fst⟩, none, cfg, x.2.map Prod.snd)
    change (Client.conversation [msg "user" "q",m,msg "user" "more"] >>= next) = _
    rw [hc]; rfl

private def projected (r : String) : List (Nat × Turn) :=
  [(0, userText "q"), (1, ⟨.assistant,[⟨.reasoning r,none,false⟩,txt "a"]⟩), (2, userText "more")]

private theorem prepare_plain (r : String) (hn : r ≠ "") (p : Profile)
    (hp : p = asR pRC ∨ p = asR pRS) (ids : String → String) :
    prepare p none (turns r) ids = projected r := by
  have h : foreignPart p r false = some ⟨.reasoning r, none, false⟩ := by
    rcases hp with rfl | rfl <;>
      simp [foreignPart, asText, asR, pRC, pRS, prof, Module.plainReasoning, hn]
  simp only [prepare, turns, indexed, List.filterMap_cons, List.filterMap_nil, preparePart,
    owned, h, Option.map, renamePart]
  rfl

private def body (r key model : String) : NativeRequest :=
  ⟨"/chat/completions", [], obj [("model",str model),
    ("messages",arr [msg "user" "q", obj [("role",str "assistant"), ("content",str "a"), (key,str r)],
      msg "user" "more"]), ("max_tokens",num 100), ("reasoning_effort",str "none"), ("stream",.bool false)]⟩

private theorem emitted (p : Profile) (r k : String) (hn : r ≠ "")
    (hp : (p = asR pRC ∧ k = "reasoning_content") ∨ (p = asR pRS ∧ k = "reasoning"))
    (q : NativeRequest) (he : encode p (turns r) cfg (clientPath [0,1,2]) = .ok q) :
    pairIn k (str r) q.body = true := by
  have pp := prepare_plain r hn p (hp.imp And.left And.left)
  have send : Chat.encode ⟨p,cfg,"none",[],[],projected r⟩ = .ok (body r k p.model) := by
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp only [Chat.encode, projected, Chat.turnMessages, Chat.assistantMessage,
        List.mapM_nil, Chat.sendsReasoning, Chat.flavor, indexed,
        bind, Except.bind, pure, Except.pure] <;> try rfl
  have hp0 : p.requestTail = false := by rcases hp with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl
  have hl : level p cfg.effort = some "none" := by rcases hp with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl
  have hu : uncarriedMember p.module cfg = none := by rcases hp with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl
  have hw : wire p.module = Chat.wire := by rcases hp with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl
  simp only [encode, RequestTail.project, RequestTail.enabled, hp0, hw, hl, hu,
    show cfg.endUser = none from rfl, pp, show (turns r).tools = [] from rfl,
    show prepareSystem (turns r) = [] from rfl, show (turns r).turns ≠ [] from List.cons_ne_nil _ _,
    show cfg.maxOutputTokens ≠ some 0 by decide, show choiceOk [] cfg.toolChoice = true from rfl,
    Bool.false_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
    show Chat.wire.encode = Chat.encode from rfl, send] at he
  split at he
  · cases he
    simp [body, obj, mems, arr, items, msg, str, pairIn, pairInItems, pairInMembers, numEq]
  · cases he

theorem plainReasoning : PlainReasoning Spec.spec := by
  intro r hn fs hf p o
  have read := read_plain r hn fs hf
  have ref := read_plain r hn [("reasoning_content",str r)] (by simp)
  constructor
  · simp only [chat_iff, answer, readClient, read, ref]
  · have aux (hp : p = asR pRC ∨ p = asR pRS) (q : NativeRequest)
        (h : Spec.spec (.chat p (plainReq fs)) (.request q)) :
        encode p (turns r) cfg (clientPath [0,1,2]) = .ok q := by
      rw [chat_iff] at h
      have hr : readClient p (plainReq fs) = .ok ("gpt", turns r, cfg, [0,1,2]) := by
        unfold readClient
        rw [read]
        rcases hp with rfl | rfl <;> rfl
      simp only [answer, hr] at h
      cases he : encode p (turns r) cfg (clientPath [0,1,2]) with
      | error _ => rw [he] at h; cases h
      | ok _ => rw [he] at h; cases h; rfl
    constructor
    · intro hp h q ho; subst o; exact emitted p r _ hn (.inl ⟨hp,rfl⟩) q (aux (.inl hp) q h)
    · intro hp h q ho; subst o; exact emitted p r _ hn (.inr ⟨hp,rfl⟩) q (aux (.inr hp) q h)

end Critic.History
