import Spec
import Impl.Sha256
import Impl.Seal
import Impl.Json
import Std.Data.HashMap
import Std.Data.HashSet
/-
Impl.Encode: a neutral conversation encoded into the native request of a profile's module.

Contract (`encode_eq`): for every profile, conversation, settings and path into the command, the
same native request, or the same neutral error, as `Spec.encode`.

The encode path is `Spec.encode` with the seal rule (`accepts`, `owned`, `preparePart`, `prepare`)
copied here with the hash of a prefix as a parameter `H`. Run with `Spec.prefixHash` the copy is
`Spec.encode` itself (`encodeWith_spec`). The program (`encodeFast`) reads each prefix hash from a
table of thunks computed by the incremental SHA-256 of Impl/Seal.lean, which feeds the digest
piece by piece and never builds it (`Impl.Seal.hashFrom_eq`, `Impl.Seal.hashDigest_eq`); here each
string is fed by `String.foldl`, its characters read in place (`SealF.dTurnF_eq`).

No list lookup over the conversation: the ids are deduplicated and assigned with hash sets
(`Ids.idMapF_eq`) and renamed through a hash map that agrees with `List.lookup` (`Ids.mapOf_lookup`);
Gemini finds the call a tool result answers and the anchor of a clearing instruction, and chat
completions the name of a call, in maps built once per encode (`Gem.coOf_eq`, `ChatF.cnOf_eq`).
-/
namespace Impl.Ids
open Std

/-- `List.eraseDupsBy.loop (· == ·)` with the ids seen so far also in a set. -/
def dedup (seen : HashSet String) (acc : List String) : List String → List String
  | [] => acc.reverse
  | a :: l => if seen.contains a then dedup seen acc l else dedup (seen.insert a) (a :: acc) l

theorem dedup_eq (l : List String) : ∀ (seen : HashSet String) (acc : List String),
    (∀ x, seen.contains x = acc.any (fun b => x == b)) →
    dedup seen acc l = List.eraseDupsBy.loop (· == ·) l acc := by
  induction l with
  | nil => intro seen acc _; simp [dedup, List.eraseDupsBy.loop]
  | cons a l ih =>
    intro seen acc h
    simp only [dedup, List.eraseDupsBy.loop]
    rw [← h a]
    cases hc : seen.contains a
    · simp only [Bool.false_eq_true, ite_false]
      apply ih
      intro x
      simp only [HashSet.contains_insert, List.any_cons, h x]
      cases hx : (a == x) <;> cases hx' : (x == a) <;> simp_all [beq_iff_eq]
    · simp only [ite_true]
      exact ih seen acc h

theorem eraseDups_eq (l : List String) : dedup ∅ [] l = l.eraseDups := by
  rw [dedup_eq l ∅ [] (by intro x; simp)]
  rfl

/-- `Spec.nextFree` with the used names in a set. -/
def nextFreeF (used : HashSet String) : (fuel n : Nat) → String × Nat
  | 0, n => (Spec.candidate n, n + 1)
  | f + 1, n => if used.contains (Spec.candidate n) then nextFreeF used f (n + 1) else (Spec.candidate n, n + 1)

theorem nextFreeF_eq (used : HashSet String) (l : List String)
    (h : ∀ x, used.contains x = l.contains x) : ∀ f n, nextFreeF used f n = Spec.nextFree l f n
  | 0, n => rfl
  | f + 1, n => by
    simp only [nextFreeF, Spec.nextFree, h]
    split <;> simp [nextFreeF_eq used l h f]

/-- `Spec.assignIds` with the names given so far in a set, and their number. -/
def assignF (idOk : String → Bool) (names : HashSet String) (len : Nat) :
    Nat → List String → List (String × String)
  | _, [] => []
  | n, b :: bs =>
    if idOk b && !names.contains b then (b, b) :: assignF idOk (names.insert b) (len + 1) n bs
    else
      let (x, n') := nextFreeF names len n
      (b, x) :: assignF idOk (names.insert x) (len + 1) n' bs

theorem assignF_eq (idOk : String → Bool) (bs : List String) : ∀ (names : HashSet String)
    (l : List String) (n : Nat), (∀ x, names.contains x = l.contains x) →
    assignF idOk names l.length n bs = Spec.assignIds idOk l n bs := by
  induction bs with
  | nil => intro names l n _; rfl
  | cons b bs ih =>
    intro names l n h
    have hi : ∀ y, ∀ x, (names.insert y).contains x = (y :: l).contains x := by
      intro y x
      simp only [HashSet.contains_insert, List.contains_cons, h x]
      cases hx : (y == x) <;> cases hx' : (x == y) <;> simp_all [beq_iff_eq]
    simp only [assignF, Spec.assignIds, h b, nextFreeF_eq names l h]
    split
    · rw [← ih _ _ _ (hi b)]; rfl
    · rw [← ih _ _ _ (hi _)]; rfl

/-- `assignF` by a loop: the pairs made so far are pushed onto an Array (`assignF` keeps one stack
frame per id). -/
def assignA (idOk : String → Bool) (acc : Array (String × String)) (names : HashSet String) (len : Nat) :
    Nat → List String → Array (String × String)
  | _, [] => acc
  | n, b :: bs =>
    if idOk b && !names.contains b then assignA idOk (acc.push (b, b)) (names.insert b) (len + 1) n bs
    else
      let (x, n') := nextFreeF names len n
      assignA idOk (acc.push (b, x)) (names.insert x) (len + 1) n' bs

theorem assignA_eq (idOk : String → Bool) : ∀ (bs : List String) (acc : Array (String × String))
    (names : HashSet String) (len n : Nat),
    (assignA idOk acc names len n bs).toList = acc.toList ++ assignF idOk names len n bs
  | [], acc, names, len, n => by simp [assignA, assignF]
  | b :: bs, acc, names, len, n => by
    simp only [assignA, assignF]
    split
    · rw [assignA_eq idOk bs]; simp
    · generalize nextFreeF names len n = p
      obtain ⟨x, n'⟩ := p
      simp only []
      rw [assignA_eq idOk bs]; simp

/-- The rewriting of the ids, as a list (`Spec.idMap`). -/
def idMapF (c : Spec.Conversation) (idOk : String → Bool) : List (String × String) :=
  (assignA idOk #[] ∅ 0 0 (dedup ∅ [] (c.turns.flatMap fun t => t.parts.flatMap (·.common.ids)))).toList

theorem idMapF_eq (c : Spec.Conversation) (idOk : String → Bool) : idMapF c idOk = Spec.idMap c idOk := by
  simp only [idMapF, assignA_eq, Spec.idMap, Spec.allIds, eraseDups_eq]
  simp only [List.toList_toArray, Array.toList_empty, List.nil_append]
  exact assignF_eq idOk _ ∅ [] 0 (by intro x; simp)

/-- A list of pairs as a map: the first pair of each key, as `List.lookup` reads it. -/
def mapOf {α β : Type} [BEq α] [Hashable α] (l : List (α × β)) : HashMap α β :=
  l.foldl (fun m (a, b) => m.insertIfNew a b) ∅

theorem foldl_lookup {α β : Type} [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]
    (l : List (α × β)) : ∀ (m : HashMap α β) (k : α),
    (l.foldl (fun m (a, b) => m.insertIfNew a b) m)[k]? = (m[k]?).or (l.lookup k) := by
  induction l with
  | nil => intro m k; simp
  | cons p l ih =>
    intro m k
    obtain ⟨a, b⟩ := p
    simp only [List.foldl_cons, ih, HashMap.getElem?_insertIfNew, List.lookup_cons]
    by_cases hk : k = a
    · subst hk
      by_cases hm : k ∈ m
      · have : (m[k]?).isSome := HashMap.mem_iff_isSome_getElem?.mp hm
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this
        simp [hm, hv]
      · have : m[k]? = none := HashMap.getElem?_eq_none hm
        simp [hm, this]
    · have h1 : (a == k) = false := by simp [beq_iff_eq]; exact fun e => hk e.symm
      have h2 : (k == a) = false := by simp [beq_iff_eq]; exact hk
      simp [h1, h2]

theorem mapOf_lookup {α β : Type} [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]
    (l : List (α × β)) (k : α) : (mapOf l)[k]? = l.lookup k := by
  simp [mapOf, foldl_lookup]

theorem rename_eq (l : List (String × String)) :
    (fun id => ((mapOf l)[id]?).getD id) = Spec.rename l := by
  funext id; simp [Spec.rename, mapOf_lookup]

end Impl.Ids

namespace Impl.Gem
open Spec Spec.Gemini Std

abbrev Co := Nat → String → Option (String × Option String)

def part (co : Co) (k j : Nat) (first : Bool) (y : Part) : Except Reject (List GPart) :=
  let own := own y
  match y.common, own with
  | .text s, _ => pure [⟨.text s, false, own.bind nonempty⟩]
  | .image i, _ => pure [⟨media i, false, own.bind nonempty⟩]
  | .file f _, _ => pure [⟨media f, false, own.bind nonempty⟩]
  | .reasoning s, some g => pure [⟨.text s, true, nonempty g⟩]
  | .reasoning _, none => pure []
  | .artifact, some g => pure [⟨.text "", false, nonempty g⟩]
  | .artifact, none => pure []
  | .toolCall id n a, some g =>
    pure [⟨.call n a (if hadId g then some id else none), false,
      (callSignature g).or (if first then some dummySignature else none)⟩]
  | .toolCall _ n a, none =>
    pure [⟨.call n a none, false, if first then some dummySignature else none⟩]
  | .toolResult id items err, _ =>
    match co k id with
    | none => invalid "a tool result that answers no earlier tool call" (some (.part k j))
    | some (name, nid) =>
      match responseOf err items with
      | some r => pure [⟨.response name r nid, false, none⟩]
      | none => unsupported "an image in a tool result" (some (.part k j))

def parts (co : Co) (k : Nat) : Bool → List (Nat × Part) → Except Reject (List GPart)
  | _, [] => pure []
  | seen, (j, y) :: ys => do
    let a ← part co k j (!seen && isCall y) y
    let b ← parts co k (seen || isCall y) ys
    pure (a ++ b)

def encodeWith (co : Co) (look : Nat → Option Turn) (x : Ctx) : Except Reject NativeRequest := do
  let system ← (indexed x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure t
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let contents ← Spec.Gemini.project look (fun k ps => parts co k false (indexed ps)) x.turns
  if x.s.asks "response_format" && (jsonFormat x.s).isNone then refuse "response_format"
  let strict ← globalStrict x.tools true
  let r : Request := ⟨system, x.s.effort != .none, x.tools, contents.filter (!·.parts.isEmpty),
    x.s.toolChoice, strict.getD x.s.strictTools, x.s.maxOutputTokens, x.s.textOnly, x.level, x.s⟩
  if Valid r then
    pure ⟨"/models/" ++ x.p.model ++ (if x.s.stream then ":streamGenerateContent?alt=sse" else ":generateContent"),
          [], r.json⟩
  else invalid "the generateContent request rules (no content, a part its role does not allow, or an unsigned functionCall in the current turn)" none

theorem parts_spec (x : Ctx) (k : Nat) : ∀ (seen : Bool) (ys : List (Nat × Part)),
    parts (callOf x) k seen ys = Spec.Gemini.parts x k seen ys
  | _, [] => rfl
  | seen, (j, y) :: ys => by
    simp only [parts, Spec.Gemini.parts, parts_spec x k _ ys]
    rfl

theorem encodeWith_spec (x : Ctx) :
    encodeWith (callOf x) (fun n => x.turns.lookup n) x = Spec.Gemini.encode x := by
  have hp : parts (callOf x) = Spec.Gemini.parts x := by
    funext k seen ys; exact parts_spec x k seen ys
  simp only [encodeWith, Spec.Gemini.encode, hp]
  rfl

/-! ## The call a tool result answers, from a map built once -/

def callVal (y : Part) : Option (String × (String × Option String)) :=
  match y.common with
  | .toolCall i n _ => some (i, (n, match own y with
      | some g => if hadId g then some i else none
      | none => none))
  | _ => none

def gOf (id : String) (y : Part) : Option (String × Option String) :=
  match callVal y with
  | some (i, v) => if i = id then some v else none
  | none => none

theorem callOf_g (x : Ctx) (k : Nat) (id : String) : callOf x k id =
    (x.turns.filter (fun e => decide (e.1 < k))).reverse.findSome?
      (fun kt => kt.2.parts.reverse.findSome? (gOf id)) := by
  simp only [callOf]
  congr; funext kt; congr; funext y
  unfold gOf callVal
  split
  · next i n a h =>
    simp only [h]
    by_cases e : i = id
    · subst e; rfl
    · simp [e]
  · next h => split <;> simp_all

abbrev CM := HashMap String (List (Nat × (String × Option String)))

def addPart (k : Nat) (m : CM) (y : Part) : CM :=
  match callVal y with
  | some (i, v) => m.insert i ((k, v) :: m.getD i [])
  | none => m

def callMap (ts : List (Nat × Turn)) : CM :=
  ts.foldl (fun m kt => kt.2.parts.foldl (addPart kt.1) m) ∅

def coOf (m : CM) : Co := fun k id =>
  ((m.getD id []).find? (fun e => decide (e.1 < k))).map (·.2)

theorem addParts_getD (k : Nat) (id : String) (ps : List Part) : ∀ (m : CM),
    (ps.foldl (addPart k) m).getD id [] = ((ps.reverse.filterMap (gOf id)).map (k, ·)) ++ m.getD id [] := by
  induction ps with
  | nil => intro m; simp
  | cons y ps ih =>
    intro m
    simp only [List.foldl_cons, ih, List.reverse_cons, List.filterMap_append, List.map_append,
      List.append_assoc]
    congr 1
    cases h : callVal y with
    | none => simp [addPart, gOf, h]
    | some p =>
      obtain ⟨i, v⟩ := p
      simp only [addPart, gOf, h, HashMap.getD_insert]
      by_cases e : i = id
      · subst e; simp [gOf, h]
      · have : (i == id) = false := by simp [e]
        simp [this, e, gOf, h]

theorem callMap_getD (id : String) (ts : List (Nat × Turn)) : ∀ (m : CM),
    (ts.foldl (fun m kt => kt.2.parts.foldl (addPart kt.1) m) m).getD id [] =
      (ts.reverse.flatMap fun kt => (kt.2.parts.reverse.filterMap (gOf id)).map (kt.1, ·)) ++ m.getD id [] := by
  induction ts with
  | nil => intro m; simp
  | cons kt ts ih =>
    intro m
    simp only [List.foldl_cons, ih, addParts_getD, List.reverse_cons, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem find_true {α : Type} : ∀ (l : List α), l.find? (fun _ => true) = l.head?
  | [] => rfl
  | _ :: _ => rfl

theorem find_false {α : Type} : ∀ (l : List α), l.find? (fun _ => false) = none
  | [] => rfl
  | _ :: l => by simp [List.find?_cons, find_false l]

theorem find_flat (k : Nat) (id : String) (L : List (Nat × Turn)) :
    (L.filter (fun e => decide (e.1 < k))).findSome? (fun kt => kt.2.parts.reverse.findSome? (gOf id)) =
    (((L.flatMap fun kt => (kt.2.parts.reverse.filterMap (gOf id)).map (kt.1, ·)).find?
      (fun e => decide (e.1 < k))).map (·.2)) := by
  induction L with
  | nil => simp
  | cons kt L ih =>
    rw [List.flatMap_cons, List.find?_append, Option.map_or, ← ih]
    by_cases h : kt.1 < k
    · rw [List.filter_cons_of_pos (by simpa using h), List.findSome?_cons]
      rw [List.find?_map]
      have : ((fun e : Nat × (String × Option String) => decide (e.1 < k)) ∘ (kt.1, ·)) = fun _ => true := by
        funext e; simp [h]
      rw [this, find_true, Option.map_map]
      have hc : ((·.2) ∘ (kt.1, ·) : (String × Option String) → (String × Option String)) = _root_.id := rfl
      rw [hc, Option.map_id, List.head?_filterMap]
      cases (kt.2.parts.reverse.findSome? (gOf id)) <;> rfl
    · rw [List.filter_cons_of_neg (by simpa using h)]
      rw [List.find?_map]
      have : ((fun e : Nat × (String × Option String) => decide (e.1 < k)) ∘ (kt.1, ·)) = fun _ => false := by
        funext e; simp [h]
      rw [this, find_false]
      rfl

theorem coOf_eq (x : Ctx) : coOf (callMap x.turns) = callOf x := by
  funext k id
  rw [callOf_g, coOf, callMap, callMap_getD, HashMap.getD_empty, List.append_nil, ← find_flat,
    ← List.filter_reverse]

end Impl.Gem

namespace Impl.ChatF
open Spec Spec.Chat Spec.Json

abbrev Cn := Nat → String → Option String

def userMessages (cn : Cn) (x : Ctx) (k : Nat) : List (Nat × Part) → List Json → Except Reject (List Json)
  | [], run => pure (userMessage run)
  | (j, y) :: ys, run =>
    match y.common with
    | .toolResult id items _ => do
      let text ← match items.mapM itemText with
        | some ts => pure ("\n".intercalate ts)
        | none => unsupported "an image in a tool result" (some (.part k j))
      let name ← match flavor x.p.module, cn k id with
        | .mistral, some n => pure [("name", Json.str n)]
        | .mistral, none => invalid "a tool result that answers no earlier tool call" (some (.part k j))
        | _, _ => pure []
      let rest ← userMessages cn x k ys []
      pure (userMessage run ++ objOf ([("role", .str "tool"), ("tool_call_id", .str id)] ++ name
        ++ [("content", .str text)]) :: rest)
    | _ => do
      let c ← userContent k j y
      userMessages cn x k ys (c :: run)

def turnMessages (cn : Cn) (x : Ctx) (k : Nat) (t : Turn) : Except Reject (List Json) :=
  match t.role with
  | .user => userMessages cn x k (indexed t.parts) []
  | .assistant => do
    let a ← collect x k (indexed t.parts)
    pure [assistantMessage (flavor x.p.module) (sendsReasoning (flavor x.p.module) x.tools) a]
  | .system none => pure (t.parts.filterMap fun y => match y.common with
      | .text s => some (objOf [("role", .str "system"), ("content", .str s)])
      | _ => none)
  | .system (some _) => unsupported "a system message cleared at the next user message" (some (.turn k))

def encodeWith (cn : Cn) (x : Ctx) : Except Reject NativeRequest := do
  let f := flavor x.p.module
  let tools := x.tools
  let system ← (indexed x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure (objOf [("role", .str "system"), ("content", .str t)])
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let messages ← (nativeTurns x.turns).mapM fun (k, t) => turnMessages cn x k t
  let maxKey := match f with | .dialect .none _ => "max_completion_tokens" | _ => "max_tokens"
  pure ⟨"/chat/completions", [], objOf ([("model", .str x.p.model), ("messages", arrOf (system ++ messages.flatten))]
    ++ (if tools.isEmpty then [] else
          [("tools", arrOf (tools.map fun t => objOf [("type", .str "function"), ("function", objOf
              ([("name", .str t.name), ("description", .str t.description), ("parameters", t.inputSchema)]
                ++ strictMember t.strict))])),
           ("tool_choice", choiceJson f x.s.toolChoice)]
          ++ (if x.s.parallelToolCalls then [] else [("parallel_tool_calls", .bool false)]))
    ++ (match x.s.maxOutputTokens with | some n => [(maxKey, nat n)] | none => [])
    ++ (if x.level = "" then [] else [("reasoning_effort", .str x.level)])
    ++ [("stream", .bool x.s.stream)]
    ++ (match f with
        | .mistral => []
        | _ => if x.s.stream then [("stream_options", objOf [("include_usage", .bool true)])] else [])
    ++ (match x.s.temperature with | some d => [("temperature", dec d)] | none => [])
    ++ (match x.s.topP with | some d => [("top_p", dec d)] | none => [])
    ++ (if x.s.stopSequences.isEmpty then [] else [("stop", arrOf (x.s.stopSequences.map Json.str))])
    ++ (match f, x.s.endUser with
        | .dialect .., some u => [("user", .str u)]
        | _, _ => [])
    ++ standard f x.s)⟩

theorem userMessages_spec (x : Ctx) (k : Nat) : ∀ (ys : List (Nat × Part)) (run : List Json),
    userMessages (callName x.turns) x k ys run = Spec.Chat.userMessages x k ys run
  | [], _ => rfl
  | (j, y) :: ys, run => by
    simp only [userMessages, Spec.Chat.userMessages, userMessages_spec x k ys]
    rfl

theorem encodeWith_spec (x : Ctx) : encodeWith (callName x.turns) x = Spec.Chat.encode x := by
  have h : turnMessages (callName x.turns) x = Spec.Chat.turnMessages x := by
    funext k t
    simp only [turnMessages, Spec.Chat.turnMessages, userMessages_spec]
    rfl
  simp only [encodeWith, Spec.Chat.encode, h]
  rfl

theorem findSome_map {α β γ : Type} (g : α → Option β) (f : β → γ) :
    ∀ (l : List α), l.findSome? (fun a => (g a).map f) = (l.findSome? g).map f
  | [] => rfl
  | a :: l => by
    simp only [List.findSome?_cons]
    cases g a <;> simp [findSome_map g f l]

theorem callName_eq (x : Ctx) (k : Nat) (id : String) :
    callName x.turns k id = (Spec.Gemini.callOf x k id).map Prod.fst := by
  rw [Gem.callOf_g]
  simp only [callName]
  rw [← findSome_map]
  congr; funext kt
  rw [← findSome_map]
  congr; funext y
  unfold Gem.gOf Gem.callVal
  split
  · next i n a h =>
    simp only [h]
    by_cases e : i = id
    · subst e; simp
    · simp [e]
  · next h => split <;> simp_all

/-- The name of the call a tool result answers, from the map of `Gem.callMap`. -/
def cnOf (m : Gem.CM) : Cn := fun k id => (Gem.coOf m k id).map Prod.fst

theorem cnOf_eq (x : Ctx) : cnOf (Gem.callMap x.turns) = callName x.turns := by
  funext k id
  simp only [cnOf, Gem.coOf_eq, callName_eq]

end Impl.ChatF

namespace Impl.SealF
open Impl.Seal

/-- `Seal.dStr`, the characters read in place from the string: no list of them is built. -/
def dStrF (s : Hs) (x : String) : Hs := x.foldl chr (dNat s x.length)

theorem dStrF_eq (s : Hs) (x : String) : dStrF s x = dStr s x := by
  simp only [dStrF, dStr, String.foldl_eq_foldl_toList, chars]

/-- `Seal.dJson`: a loop (`Seal.dRun`), strings read in place. -/
def dJsonF (s : Hs) (j : Spec.Json) : Hs := dJson s j
def dItemsF (s : Hs) (is : Spec.Json.Items) : Hs := dItems s is
def dMembersF (s : Hs) (ms : Spec.Json.Members) : Hs := dMembers s ms

theorem dJsonF_eq (s : Hs) (j : Spec.Json) : dJsonF s j = dJson s j := rfl
theorem dItemsF_eq (s : Hs) (is : Spec.Json.Items) : dItemsF s is = dItems s is := rfl
theorem dMembersF_eq (s : Hs) (ms : Spec.Json.Members) : dMembersF s ms = dMembers s ms := rfl

def dMediaF (s : Hs) : Spec.Media → Hs
  | .url m u => dStrF (dStrF (chr s 'u') m) u
  | .inline m d => dStrF (dStrF (chr s 'i') m) d

theorem dMediaF_eq (s : Hs) (x : Spec.Media) : dMediaF s x = dMedia s x := by
  cases x <;> simp only [dMediaF, dMedia, dStrF_eq]

def dOptF (s : Hs) : Option String → Hs
  | some x => dStrF (chr s '+') x
  | none => chr s '-'

theorem dOptF_eq (s : Hs) (o : Option String) : dOptF s o = dOpt s o := by
  cases o <;> simp only [dOptF, dOpt, dStrF_eq]

def dResultItemF (s : Hs) : Spec.ResultItem → Hs
  | .text x => dStrF (chr s 'T') x
  | .image i => dMediaF (chr s 'I') i
  | .json v => dJsonF (chr s 'J') v

theorem dResultItemF_eq : dResultItemF = dResultItem := by
  funext s x
  cases x <;> simp only [dResultItemF, dResultItem, dStrF_eq, dMediaF_eq, dJsonF_eq]

def dCommonF (s : Hs) : Spec.Common → Hs
  | .text x => dStrF (chr s 'T') x
  | .image i => dMediaF (chr s 'I') i
  | .file m n => dOptF (dMediaF (chr s 'F') m) n
  | .toolCall id n a => dMembersF (dStrF (dStrF (chr s 'C') id) n) a
  | .toolResult id cs e => dBool (dList dResultItemF (dStrF (chr s 'R') id) cs) e
  | .reasoning x => dStrF (chr s 'H') x
  | .artifact => chr s 'A'

theorem dCommonF_eq (s : Hs) (x : Spec.Common) : dCommonF s x = dCommon s x := by
  cases x <;> simp only [dCommonF, dCommon, dStrF_eq, dMediaF_eq, dOptF_eq, dMembersF_eq,
    dResultItemF_eq]

def dSealedF (s : Hs) : Option Spec.Sealed → Hs
  | none => chr s '-'
  | some x => dStrF (chr s '+') x.payload

theorem dSealedF_eq (s : Hs) (o : Option Spec.Sealed) : dSealedF s o = dSealed s o := by
  cases o <;> simp only [dSealedF, dSealed, dStrF_eq]

def dPartF (s : Hs) (p : Spec.Part) : Hs := dSealedF (dCommonF s p.common) p.sealed

theorem dPartF_eq : dPartF = dPart := by
  funext s p; simp only [dPartF, dPart, dCommonF_eq, dSealedF_eq]

def dTurnF (s : Hs) (t : Spec.Turn) : Hs := dList dPartF (dRole s t.role) t.parts

theorem dTurnF_eq : dTurnF = dTurn := by
  funext s t; simp only [dTurnF, dTurn, dPartF_eq]

end Impl.SealF

namespace Impl

abbrev PrefixFn := Spec.Conversation → Nat → String

open Spec in
/-- `Spec.owned`, the prefix hashed by `H`. -/
def ownedWith (H : PrefixFn) (p : Profile) (u : Option String) (c : Conversation) (k : Nat)
    (x : Part) : Option String :=
  match x.sealed with
  | some s => if accepts p u (H c k) s.tag then some s.payload else none
  | none => none

open Spec in
/-- `Spec.preparePart` on `ownedWith H`. -/
def preparePartWith (H : PrefixFn) (p : Profile) (u : Option String) (c : Conversation)
    (k : Nat) (t : Turn) (x : Part) : Option Part :=
  match ownedWith H p u c k x with
  | some _ => some x
  | none =>
    match x.common with
    | .reasoning s => foreignPart p s x.cacheBreakpoint
    | .artifact => none
    | .toolCall id n a =>
      if t.role == .assistant && t.answers id then some ⟨.text (callText n a), none, x.cacheBreakpoint⟩
      else some { x with sealed := none }
    | .toolResult _ items _ =>
      if t.role == .assistant then some ⟨.text (resultText items), none, x.cacheBreakpoint⟩
      else some { x with sealed := none }
    | _ => some { x with sealed := none }

open Spec in
/-- `Spec.prepare` on `preparePartWith H`. -/
def prepareWith (H : PrefixFn) (p : Profile) (u : Option String) (c : Conversation)
    (ids : String → String) : List (Nat × Turn) :=
  (indexed c.turns).filterMap fun (k, t) =>
    let ps := t.parts.filterMap fun x => (preparePartWith H p u c k t x).map (renamePart ids)
    if ps.isEmpty then none else some (k, { t with parts := ps })

open Spec in
/-- `Spec.encode` on `prepareWith H`. -/
def encodeWith (H : PrefixFn) (p : Profile) (c : Conversation) (s : Settings)
    (path : Loc → String) : Except NeutralError NativeRequest :=
  let w := wire p.module
  let no := fun (cls : ErrorClass) (rule : String) (param : Option String) =>
    Except.error (gatewayError p cls cls.status rule param none)
  if c.turns = [] then no .invalidRequest "a conversation with no turn" (some "turns") else
  if s.maxOutputTokens = some 0 then no .invalidRequest "an output limit of 0" (some "max_tokens") else
  if !choiceOk c.tools s.toolChoice then
    no .invalidRequest "a tool choice naming no tool of the request" (some "tool_choice") else
  match level p s.effort with
  | none => no .unsupportedFeature ("reasoning effort " ++ s.effort.name) (some "reasoning_effort")
  | some l =>
      match uncarriedMember p.module s with
      | some k => .error (rejectError p path ⟨true, unsupportedForTarget, some (.setting k)⟩)
      | none =>
      match w.encode ⟨p, s, l, prepareSystem c, c.tools,
          RequestTail.project p s.endUser c (rename (idMap c w.idOk))
            (fun tail => ⟨fun k => H (RequestTail.prior c k tail) (k + 1)⟩) indexed
            (preparePartWith H p s.endUser c) (prepareWith H p s.endUser c)⟩ with
      | .error r => .error (rejectError p path r)
      | .ok req => if requestSize req ≤ p.contextLimit then .ok req else .error (overLimit p (requestSize req))

/-- The copy run with the specification's SHA-256 is `Spec.encode`. -/
theorem encodeWith_spec (p : Spec.Profile) (c : Spec.Conversation) (s : Spec.Settings)
    (path : Spec.Loc → String) : encodeWith Spec.prefixHash p c s path = Spec.encode p c s path :=
  rfl

/-! ## The prefix hashes computed once per encode

The seal rule reads the exact prefix from `hk`. The table stores the unfinalized state before
each turn through the last possible lookup. Nothing is hashed when there is no seal from this
issuer. -/

open Spec in
/-- `ownedWith` with the prefix hash of turn `k` read from `hk k`, and `accepts` written out: `&&`
evaluates its right side only when its left side holds, so the hash is read only for a seal of the
profile's own module, issuer, account and model. -/
def ownedK (hk : Nat → String) (p : Profile) (u : Option String) (k : Nat) (x : Part) :
    Option String :=
  match x.sealed with
  | some s =>
    if s.tag.module == p.module && s.tag.issuer == p.issuer
        && ((!p.accountBound && !s.tag.account.startsWith "scope:") || s.tag.account == p.account) && modelReads p s.tag
        && s.tag.prefixHash == hk k && (!p.module.bindsEndUser || s.tag.endUser == u)
    then some s.payload else none
  | none => none

open Spec in
def preparePartK (hk : Nat → String) (p : Profile) (u : Option String) (k : Nat) (t : Turn)
    (x : Part) : Option Part :=
  match ownedK hk p u k x with
  | some _ => some x
  | none =>
    match x.common with
    | .reasoning s => foreignPart p s x.cacheBreakpoint
    | .artifact => none
    | .toolCall id n a =>
      if t.role == .assistant && t.answers id then some ⟨.text (callText n a), none, x.cacheBreakpoint⟩
      else some { x with sealed := none }
    | .toolResult _ items _ =>
      if t.role == .assistant then some ⟨.text (resultText items), none, x.cacheBreakpoint⟩
      else some { x with sealed := none }
    | _ => some { x with sealed := none }

open Spec in
def prepareK (hk : Nat → String) (p : Profile) (u : Option String) (c : Conversation)
    (ids : String → String) : List (Nat × Turn) :=
  (indexed c.turns).filterMap fun (k, t) =>
    let ps := t.parts.filterMap fun x => (preparePartK hk p u k t x).map (renamePart ids)
    if ps.isEmpty then none else some (k, { t with parts := ps })

theorem prepareWith_K (H : PrefixFn) (p : Spec.Profile) (u : Option String)
    (c : Spec.Conversation) (ids : String → String) :
    prepareWith H p u c ids = prepareK (H c) p u c ids := rfl

section PrefixTable
open Seal SealF

/-- The state before a turn, and its hash when a seal asks for it. -/
structure PrefixEntry where
  state : Hs
  hash : Thunk String

def entry (s : Hs) : PrefixEntry := ⟨s, Thunk.mk fun _ => close s⟩

/-- One step per original turn, without ever finalizing the running state. The final entry is
for the turn immediately after `ts`; neither that turn nor its suffix needs to be fed. -/
def tableGo : List Spec.Turn → Hs → Array PrefixEntry → Array PrefixEntry
  | [], s, a => a.push (entry s)
  | t :: ts, s, a => tableGo ts (frameWith dTurnF t s) (a.push (entry s))

def boundStep (p : Spec.Profile) (acc : Nat × Nat) (t : Spec.Turn) : Nat × Nat :=
  let mine := t.parts.any fun x => match x.sealed with
    | some z => z.tag.module == p.module && z.tag.issuer == p.issuer
    | none => false
  (acc.1 + 1, if mine then acc.1 + 1 else acc.2)

/-- One past the last potentially needed index. This is a work bound only, not a seal check:
even for a lookup outside it, `entryAt` computes the full answer. -/
def needed (p : Spec.Profile) (ts : List Spec.Turn) : Nat :=
  (ts.foldl (boundStep p) (0, 0)).2

def table (p : Spec.Profile) (c : Spec.Conversation) : Array PrefixEntry :=
  match needed p c.turns with
  | 0 => #[]
  | n + 1 => tableGo (c.turns.take n) (head c) #[]

def fullEntry (c : Spec.Conversation) (k : Nat) : PrefixEntry :=
  entry ((c.turns.take k).foldl dFrame (head c))

def entryAt (c : Spec.Conversation) (tbl : Array PrefixEntry) (k : Nat) : PrefixEntry :=
  match tbl[k]? with
  | some e => e
  | none => fullEntry c k

def hashAt (c : Spec.Conversation) (tbl : Array PrefixEntry) (k : Nat) : String :=
  (entryAt c tbl k).hash.get

/-- Build this closure once per final instruction: it appends that turn's frame to a snapshot of the
same state as the exact check. -/
def tailAt (c : Spec.Conversation) (tbl : Array PrefixEntry) (tail : Spec.Turn) :
    Spec.RequestTail.TailHashes :=
  let commit := Thunk.mk fun _ => hex (dTurnF init tail)
  ⟨fun k => close (appendFrame dTurnF tail commit (entryAt c tbl k).state)⟩

/-- Entries agree with independent prefix folds, not just at the indices we expect to read. -/
def Good (c : Spec.Conversation) (a : Array PrefixEntry) : Prop :=
  ∀ i e, a[i]? = some e → e = fullEntry c i

theorem good_push (c : Spec.Conversation) (a : Array PrefixEntry) (g : Good c a) :
    Good c (a.push (fullEntry c a.size)) := by
  intro i e h
  rw [Array.getElem?_push] at h
  split at h
  · next hi => subst i; exact (Option.some.inj h).symm
  · exact g i e h

theorem tableGo_good (c : Spec.Conversation) (ts post : List Spec.Turn) :
    ∀ (pre : List Spec.Turn) (a : Array PrefixEntry), c.turns = pre ++ ts ++ post →
      a.size = pre.length → Good c a →
      Good c (tableGo ts (pre.foldl dFrame (head c)) a) := by
  induction ts with
  | nil =>
    intro pre a hc hs g
    rw [tableGo]
    simpa only [fullEntry, hs, hc, List.append_nil, List.take_left] using good_push c a g
  | cons t ts ih =>
    intro pre a hc hs g
    have step : Good c (a.push (entry (pre.foldl dFrame (head c)))) := by
      simpa only [fullEntry, hs, hc, List.append_assoc, List.take_left] using good_push c a g
    rw [tableGo, dTurnF_eq]
    have recStep := ih (pre ++ [t]) _ (by simp [hc, List.append_assoc]) (by simp [hs]) step
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at recStep
    exact recStep

theorem table_good (p : Spec.Profile) (c : Spec.Conversation) : Good c (table p c) := by
  unfold table
  split
  · intro i e h; simp at h
  · next n _ =>
    exact tableGo_good c _ (c.turns.drop n) [] #[] (by simp) rfl (by intro i e h; simp at h)

private theorem boundStep_fold (p : Spec.Profile) (ts : List Spec.Turn) (a : Nat × Nat)
    (ha : a.2 ≤ a.1) :
    let b := ts.foldl (boundStep p) a
    b.1 = a.1 + ts.length ∧ a.2 ≤ b.2 ∧ b.2 ≤ b.1 := by
  induction ts generalizing a with
  | nil => exact ⟨rfl, Nat.le_refl _, ha⟩
  | cons t ts ih =>
    have step : a.2 ≤ (boundStep p a t).2 ∧ (boundStep p a t).2 ≤ (boundStep p a t).1 := by
      simp only [boundStep]; split <;> omega
    obtain ⟨h,lo,hi⟩ := ih (boundStep p a t) step.2
    exact ⟨by rw [List.foldl_cons, h]; simp only [boundStep, List.length_cons]; omega, Nat.le_trans step.1 lo, hi⟩

private theorem tableGo_size (ts : List Spec.Turn) (s : Hs) (a : Array PrefixEntry) :
    (tableGo ts s a).size = a.size + ts.length + 1 := by
  induction ts generalizing s a with
  | nil => simp [tableGo]
  | cons t ts ih => rw [tableGo, ih, Array.size_push, List.length_cons]; omega

/-- The fallback is not the reason the equivalence holds: for any seal from the target module
and issuer, both lookups have an actual table entry, regardless of tag or prefix validity. -/
theorem table_covers (p : Spec.Profile) (c : Spec.Conversation) (pre post : List Spec.Turn)
    (t : Spec.Turn) (x : Spec.Part) (z : Spec.Sealed) (hc : c.turns = pre ++ t :: post)
    (hx : x ∈ t.parts) (hz : x.sealed = some z) (hm : z.tag.module = p.module)
    (hi : z.tag.issuer = p.issuer) : (table p c)[pre.length]? = some (fullEntry c pre.length) := by
  have mine : (t.parts.any fun y => match y.sealed with
    | some v => v.tag.module == p.module && v.tag.issuer == p.issuer
    | none => false) = true := List.any_eq_true.mpr ⟨x, hx, by simp [hz, hm, hi]⟩
  have lt : pre.length < needed p c.turns := by
    change pre.length < (c.turns.foldl (boundStep p) (0, 0)).2
    rw [hc, List.foldl_append, List.foldl_cons]
    let a := pre.foldl (boundStep p) (0, 0)
    have h : a.1 = pre.length := by simpa [a] using (boundStep_fold p pre (0, 0) (by decide)).1
    have hb : (boundStep p a t).2 = pre.length + 1 := by simp only [boundStep, mine, h, ite_true]
    have hnext : (boundStep p a t).2 ≤ (boundStep p a t).1 := by rw [hb]; simp [boundStep, h]
    exact Nat.lt_of_succ_le (Nat.le_trans (Nat.le_of_eq hb.symm) (boundStep_fold p post (boundStep p a t) hnext).2.1)
  have idx : pre.length < (table p c).size := by
    unfold table; split
    · omega
    · rw [tableGo_size, List.length_take, hc, List.length_append, List.length_cons, Array.size_empty]; omega
  rw [Array.getElem?_eq_getElem idx, table_good p c pre.length _ (Array.getElem?_eq_getElem idx)]

theorem entryAt_good (p : Spec.Profile) (c : Spec.Conversation) (k : Nat) :
    entryAt c (table p c) k = fullEntry c k := by
  unfold entryAt
  split
  · next e h => exact table_good p c k e h
  · rfl

theorem hashAt_good (p : Spec.Profile) (c : Spec.Conversation) :
    hashAt c (table p c) = Spec.prefixHash c := by
  funext k
  rw [hashAt, entryAt_good, ← hashFrom_eq c k]
  rfl

theorem tailAt_good (p : Spec.Profile) (c : Spec.Conversation) :
    tailAt c (table p c) = Spec.RequestTail.alternative c := by
  funext tail
  unfold tailAt Spec.RequestTail.alternative
  apply congrArg Spec.RequestTail.TailHashes.mk
  funext k
  simp only [entryAt_good, fullEntry, entry, dTurnF_eq]
  have le : (c.turns.take k ++ [tail]).length ≤ k + 1 := by simp [Nat.min_le_left]
  have h := close_eq c (c.turns.take k ++ [tail])
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
  refine h.trans ?_
  simp only [Spec.RequestTail.prior, Spec.prefixHash, Spec.prefixDigest, List.take_length,
    List.take_of_length_le le]

end PrefixTable

/-- `Spec.requestSize`, the body's compact text written into a String builder. -/
def requestSizeB (req : Spec.NativeRequest) : Nat := (Impl.Json.compactB req.body).utf8ByteSize

theorem requestSizeB_eq : requestSizeB = Spec.requestSize := by
  funext req; rw [requestSizeB, Spec.requestSize_eq, Impl.Json.compactB_eq]

open Spec in
/-- The module's encode; on Gemini the copy whose tool results find their call, and clearing
instructions their user anchor, in maps built once (`Gem.coOf_eq`, `Ids.mapOf_lookup`); on chat
completions and Mistral the copy whose tool messages find the name of their call in that map
(`ChatF.cnOf_eq`). -/
def wireEncode (m : Module) (x : Ctx) : Except Reject NativeRequest :=
  match m with
  | .gemini _ =>
    let cm := Gem.callMap x.turns
    let mt := Ids.mapOf x.turns
    Gem.encodeWith (Gem.coOf cm) (fun n => mt[n]?) x
  | .chat _ _ =>
    let cm := Gem.callMap x.turns
    ChatF.encodeWith (ChatF.cnOf cm) x
  | .mistral =>
    let cm := Gem.callMap x.turns
    ChatF.encodeWith (ChatF.cnOf cm) x
  | _ => (wire m).encode x

theorem wireEncode_eq (m : Spec.Module) (x : Spec.Ctx) : wireEncode m x = (Spec.wire m).encode x := by
  cases m with
  | gemini _ =>
    have h : (fun n => (Ids.mapOf x.turns)[n]?) = fun n => x.turns.lookup n := by
      funext n; exact Ids.mapOf_lookup x.turns n
    simp only [wireEncode, Gem.coOf_eq, h]
    exact Gem.encodeWith_spec x
  | chat _ _ => simp only [wireEncode, ChatF.cnOf_eq]; exact ChatF.encodeWith_spec x
  | mistral => simp only [wireEncode, ChatF.cnOf_eq]; exact ChatF.encodeWith_spec x
  | _ => rfl

/-- The rewriting of an id, read from the map of the rewritings, built once per encode. -/
def renameF (mp : Std.HashMap String String) (id : String) : String := (mp[id]?).getD id

theorem renameF_eq (c : Spec.Conversation) (idOk : String → Bool) :
    renameF (Ids.mapOf (Ids.idMapF c idOk)) = Spec.rename (Spec.idMap c idOk) := by
  rw [← Ids.rename_eq, Ids.idMapF_eq]; rfl

open Spec in
/-- `encodeWith H` with the prefix hashes read from the table. -/
def encodeFast (p : Profile) (c : Conversation) (s : Settings)
    (path : Loc → String) : Except NeutralError NativeRequest :=
  let w := wire p.module
  let no := fun (cls : ErrorClass) (rule : String) (param : Option String) =>
    Except.error (gatewayError p cls cls.status rule param none)
  if c.turns = [] then no .invalidRequest "a conversation with no turn" (some "turns") else
  if s.maxOutputTokens = some 0 then no .invalidRequest "an output limit of 0" (some "max_tokens") else
  if !choiceOk c.tools s.toolChoice then
    no .invalidRequest "a tool choice naming no tool of the request" (some "tool_choice") else
  match level p s.effort with
  | none => no .unsupportedFeature ("reasoning effort " ++ s.effort.name) (some "reasoning_effort")
  | some l =>
      match uncarriedMember p.module s with
      | some k => .error (rejectError p path ⟨true, unsupportedForTarget, some (.setting k)⟩)
      | none =>
      let tbl := table p c
      let mp := Ids.mapOf (Ids.idMapF c w.idOk)
      match wireEncode p.module ⟨p, s, l, prepareSystem c, c.tools,
          RequestTail.project p s.endUser c (renameF mp) (tailAt c tbl) indexed
            (preparePartK (hashAt c tbl) p s.endUser) (prepareK (hashAt c tbl) p s.endUser c)⟩ with
      | .error r => .error (rejectError p path r)
      | .ok req => if requestSizeB req ≤ p.contextLimit then .ok req else .error (overLimit p (requestSizeB req))

theorem encodeFast_eq (p : Spec.Profile) (c : Spec.Conversation)
    (s : Spec.Settings) (path : Spec.Loc → String) :
    encodeFast p c s path = encodeWith Spec.prefixHash p c s path := by
  simp only [encodeFast, encodeWith, hashAt_good p c, tailAt_good p c, requestSizeB_eq,
    wireEncode_eq, renameF_eq]
  rfl

def encode (p : Spec.Profile) (c : Spec.Conversation) (s : Spec.Settings)
    (path : Spec.Loc → String) : Except Spec.NeutralError Spec.NativeRequest :=
  encodeFast p c s path

theorem encode_eq (p : Spec.Profile) (c : Spec.Conversation) (s : Spec.Settings)
    (path : Spec.Loc → String) : encode p c s path = Spec.encode p c s path := by
  rw [encode, encodeFast_eq, encodeWith_spec]

end Impl
