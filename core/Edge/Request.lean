import Impl.Edge.Request
/-
The laws of Impl/Edge/Request.lean, of the functions that run.
-/
namespace Edge.Request
open Spec Spec.Edge Impl.Edge Impl.Edge.Request

/-- No two members of one name: every reader finds the same values. -/
def Distinct (ms : Members) : Prop := (ms.map (·.1)).Nodup

/-- A value with private state in it: a provider's, or the gateway's. Under `parameters` is the
description of a tool's data, where the names are not the protocol's. -/
inductive Private : Json → Prop
  | text {s m : String} : m ∈ ["provant:{", "provant:native-v1:"] → m.toList <:+: s.toList → Private (.str s)
  | type {ms : Json.Members} {t : String} : ("type", .str t) ∈ ms.toList →
      t ∈ ["item_reference", "reasoning", "thinking", "redacted_thinking", "artifact"] → Private (.obj ms)
  | name {ms : Json.Members} {k : String} {v : Json} : (k, v) ∈ ms.toList →
      k ∈ ["provant", "seal", "signature", "encrypted_content", "reasoning_content", "reasoning_details",
        "thinking"] → Private (.obj ms)
  | element {xs : Json.Items} {x : Json} : x ∈ xs.toList → Private x → Private (.arr xs)
  | member {ms : Json.Members} {k : String} {v : Json} : (k, v) ∈ ms.toList → k ≠ "parameters" →
      Private v → Private (.obj ms)

/-- The elements of the array `k` of a request. -/
def elems (k : String) (ms : Members) : List Json := (listOf k ms).toList

/-- `s` is the seal of the item `m`: the envelope of a reasoning item, bound to all the client shows of
it but the status, or an approval. No seal is of two lines, no approval over 1536 bytes. -/
def Sealing (m : Members) (s : Impl.Edge.Sealed) : Prop :=
  s.key = .native ∧ ('\r' ∉ s.text.toList ∧ '\n' ∉ s.text.toList) ∧
    (typeOf m = "reasoning" ∧ getStr "encrypted_content" m = "provant:native-v1:" ++ s.text ∧
        s.aad = canon (object (without ["encrypted_content", "status"] m)) ∨
      typeOf m ≠ "reasoning" ∧ ∃ f, approvalIn (typeOf m) = some f ∧ getStr f m = "apv_pv1_" ++ s.text ∧
        s.aad = "apv_pv1_" ∧ s.text.utf8ByteSize ≤ 1536)

/-- The approvals among the seals. -/
def approvals (ss : List Impl.Edge.Sealed) : List Impl.Edge.Sealed := ss.filter fun s => s.aad == "apv_pv1_"

/-- `x` is what a provider wrote, out of the seal `s`, opened to `p`: the members it held, over those
the client shows, and the seal is bound to the text of just these. -/
def Original (read : String → Option Json) (s : Impl.Edge.Sealed) (p : String) (x : Members) : Prop :=
  ∃ held seen, (read p).bind members = some held ∧ getStr "encrypted_content" held ≠ "" ∧
    s.key = .native ∧ s.aad = escaped (object seen).compact ∧ ∀ k, get k x = (get k held).or (get k seen)

/-- What is sent for the item `v` of the client, if anything; `opened`: the seals of the request, each
with what it opened to. -/
inductive Becomes (aliases : Bool) (read : String → Option Json)
    (opened : List (Impl.Edge.Sealed × Option String)) : Json → Option Json → Prop
  /-- Of a reasoning item, what the provider wrote. -/
  | original {v : Json} {m x : Members} {s : Impl.Edge.Sealed} {p : String} : members v = some m →
      typeOf m = "reasoning" → (s, some p) ∈ opened → Original read s p x → Distinct x →
      Becomes aliases read opened v (some (object x))
  /-- Or nothing: the client's own is never sent. -/
  | dropped {v : Json} {m : Members} : members v = some m → typeOf m = "reasoning" →
      Becomes aliases read opened v none
  /-- Any other item as it is, but for its id; it has no private state, and names no approval that had
  to open. -/
  | own {v : Json} {m : Members} : members v = some m → typeOf m ≠ "reasoning" → ¬ Private (object m) →
      (∀ f, approvalIn (typeOf m) = some f → (aliases = true → typeOf m = "mcp_call") ∧
        (isSet f m = true → aliases = false ∧ ¬ "apv_pv1_".toList <+: (getStr f m).toList)) →
      Becomes aliases read opened v (some (object (without ["id"] m)))
  /-- An approval by its name, as it opened. -/
  | approval {v : Json} {m : Members} {s : Impl.Edge.Sealed} {p f : String} : members v = some m →
      typeOf m ≠ "reasoning" → ¬ Private (object m) → approvalIn (typeOf m) = some f →
      (s, some p) ∈ opened → s.key = .native → s.aad = "apv_pv1_" → getStr f m = "apv_pv1_" ++ s.text →
      p ≠ "" → p.utf8ByteSize ≤ 1024 →
      Becomes aliases read opened v (some (object (put f (.str p) (without ["id"] m))))

/-- The item does not refuse the request, `host` opening its seal: a reasoning item, whatever opens;
any other without private state, if its approval opens, or does not have to. -/
def Fine (aliases : Bool) (host : Impl.Edge.Sealed → Option String) (m : Members) : Prop :=
  typeOf m = "reasoning" ∨ ¬ Private (object m) ∧ ∀ f, approvalIn (typeOf m) = some f →
    (∃ s p, Sealing m s ∧ host s = some p ∧ p ≠ "" ∧ p.utf8ByteSize ≤ 1024) ∨
    (isSet f m = true → aliases = false ∧ ¬ "apv_pv1_".toList <+: (getStr f m).toList) ∧
      (aliases = true → typeOf m = "mcp_call")

/-- An item a provider of native history is sent. -/
inductive Sent (read : String → Option Json) (opened : List (Impl.Edge.Sealed × Option String)) : Json → Prop
  /-- What a provider wrote. -/
  | original {x : Members} {s : Impl.Edge.Sealed} {p : String} : (s, some p) ∈ opened → Original read s p x →
      Sent read opened (object x)
  /-- The client's own words. -/
  | own {x : Members} : typeOf x ≠ "reasoning" → ¬ Private (object x) → get "id" x = none →
      Sent read opened (object x)
  /-- The same, with the approval they are about. -/
  | approval {x : Members} {s : Impl.Edge.Sealed} {p f : String} : typeOf x ≠ "reasoning" →
      ¬ Private (object x) → get "id" x = none → f ∈ ["id", "approval_request_id"] → (s, some p) ∈ opened →
      s.key = .native → s.aad = "apv_pv1_" → Sent read opened (object (put f (.str p) x))

/-- `x` is the item `m` of a caller authorized outside the gateway with its continuation state as it
opened, and all else as it was. -/
structure Continued (opened : List (Impl.Edge.Sealed × Option String)) (m x : Members) : Prop where
  distinct : Distinct x
  rest : ∀ k, k ∉ ["provant", "encrypted_content"] → get k x = get k m
  /-- The route of its block is what a sealed one opened to. -/
  block : ∀ b, (get "provant" m).bind members = some b → ∃ b', get "provant" x = some (object b') ∧
    Distinct b' ∧ (∀ k, k ≠ "route" → get k b' = get k b) ∧
    (isSet "route" b = false → get "route" b' = get "route" b) ∧
    (isSet "route" b = true → ∃ s p, (s, some p) ∈ opened ∧ s.key = .route ∧ s.aad = "route" ∧
      getStr "route" b = "pv-route-v1:" ++ s.text ∧ get "route" b' = some (.str p))
  none : (get "provant" m).bind members = none → get "provant" x = get "provant" m
  /-- The block of a reasoning item likewise; any other content is not a block of the gateway. -/
  content : (∃ s p, (s, some p) ∈ opened ∧ s.key = .route ∧ s.aad = "item" ∧ typeOf m = "reasoning" ∧
      getStr "encrypted_content" m = "provant:pv-route-v1:" ++ s.text ∧ get "encrypted_content" x = some (.str p)) ∨
    get "encrypted_content" x = get "encrypted_content" m ∧ (typeOf m = "reasoning" →
      ¬ "provant:pv-route-v1:".toList <+: (getStr "encrypted_content" m).toList ∧
      ¬ "provant:{".toList <+: (getStr "encrypted_content" m).toList)

/-- What is sent for the item `v` of such a caller. -/
inductive Continues (opened : List (Impl.Edge.Sealed × Option String)) : Json → Option Json → Prop
  | other {v : Json} : members v = none → Continues opened v (some v)
  | item {v : Json} {m x : Members} : members v = some m → Continued opened m x →
      Continues opened v (some (object x))

/-- The item has state of the gateway in the clear. -/
def Clear (m : Members) : Prop :=
  (∃ b, (get "provant" m).bind members = some b ∧ isSet "route" b = true ∧
    ¬ "pv-route-v1:".toList <+: (getStr "route" b).toList) ∨
  typeOf m = "reasoning" ∧ "provant:{".toList <+: (getStr "encrypted_content" m).toList

/-- The route of the item's block, and the block of a reasoning item, came out of a seal. -/
def Opened (opened : List (Impl.Edge.Sealed × Option String)) (m : Members) : Prop :=
  (∀ b, (get "provant" m).bind members = some b → isSet "route" b = true →
    ∃ s p, (s, some p) ∈ opened ∧ s.key = .route ∧ s.aad = "route" ∧ get "route" b = some (.str p)) ∧
  (typeOf m = "reasoning" →
    (∃ s p, (s, some p) ∈ opened ∧ s.key = .route ∧ s.aad = "item" ∧ get "encrypted_content" m = some (.str p)) ∨
    ¬ "provant:{".toList <+: (getStr "encrypted_content" m).toList ∧
      ¬ "provant:pv-route-v1:".toList <+: (getStr "encrypted_content" m).toList)

/-- The members of the body an edit may change: the options, and in the Responses form the two objects
some of them stand in. -/
def writable : Bool → List String
  | false => ["prompt_cache_key", "prompt_cache_retention", "safety_identifier", "metadata", "temperature",
      "top_p", "frequency_penalty", "presence_penalty", "seed", "parallel_tool_calls", "reasoning_effort",
      "verbosity"]
  | true => ["prompt_cache_key", "prompt_cache_retention", "safety_identifier", "metadata", "temperature",
      "top_p", "parallel_tool_calls", "reasoning", "text"]

/-- The members of the object `g` of a body. -/
def group (g : String) (body : Members) : Members := ((get g body).bind members).getD []

/-- What a reader may take for the option `key` in a body, whatever its spelling. -/
def spellings (responses : Bool) (key : String) (body : Members) : Members :=
  match place responses key with
  | .top k => body.filter fun m => m.1.map fold == k
  | .under g k => (group g body).filter fun m => m.1.map fold == k
  | .nowhere => []

/-- What a change makes of an option: of what was read of it, what is read now. `k` is its name where
it stands. -/
def Decided (who : Source → Option String) (k : String) (was now : Members) : Change → Prop
  | .remove => now = []
  | .add v => now = if (get k was).isSome then was else [(k, v)]
  | .set v => now = [(k, v)]
  | .identity s other => ∃ v, (who s).or (other.bind who) = some v ∧ now = [(k, .str v)]

/-- The body `out` has the option of `e` as `e` made it of the body `was`. An option the protocol does
not have is no part of the body. -/
def Settled (responses : Bool) (who : Source → Option String) (e : Edit) (was out : Members) : Prop :=
  match place responses e.key with
  | .top k => Decided who k (spellings responses e.key was) (spellings responses e.key out) e.change
  | .under _ k => Decided who k (spellings responses e.key was) (spellings responses e.key out) e.change
  | .nowhere => True

/-- `xs` is what is sent of the items `vs`, in their order: `R v none`, nothing is of `v`. -/
inductive Each (R : Json → Option Json → Prop) : List Json → List Json → Prop
  | nil : Each R [] []
  | drop {v : Json} {vs xs : List Json} : R v none → Each R vs xs → Each R (v :: vs) xs
  | send {v x : Json} {vs xs : List Json} : R v (some x) → Each R vs xs → Each R (v :: vs) (x :: xs)

/-- The laws, of the functions that run. `r` is a client's request, `out` what is sent of it, `os` what
the host opened of the listed seals, in their order. -/
structure Correct
    (nativeSlots : Bool → Members → List Impl.Edge.Sealed)
    (nativePrepare : Bool → Members → List (Option String) → (String → Option Json) → Option Members)
    (routeSlots : Members → Option (List Impl.Edge.Sealed))
    (routeOpen : Members → List (Option String) → Option Members)
    (reservedField singleCandidate : Members → Bool)
    (identityOf : String → String → List (String × String) → Bool → Source → Option String)
    (applyEdits : Bool → (Source → Option String) → List Edit → Members → Option Members)
    (passBody : String → Members → Members) : Prop where
  /-- The host is given the seals of the items, and no other text. -/
  seals : ∀ a r s, s ∈ nativeSlots a r ↔
    ∃ v ∈ elems "input" (uniq r), ∃ m, members v = some m ∧ Sealing m s
  /-- The provider keeps nothing and is pointed to nothing it kept. -/
  stateless : ∀ a r os read out, nativePrepare a r os read = some out →
    get "store" out = some (.bool false) ∧ isSet "previous_response_id" out = false ∧
    isSet "conversation" out = false
  /-- A reasoning item is what a provider wrote, out of a seal that opened: never the client's own. -/
  reasoning : ∀ a r os read out, nativePrepare a r os read = some out →
    ∀ x ∈ elems "input" out, x.getStr "type" = some "reasoning" →
      ∃ s p y, (s, some p) ∈ (nativeSlots a r).zip os ∧ Original read s p y ∧ x = object y
  unopened : ∀ a r os read out, nativePrepare a r os read = some out → (∀ o ∈ os, o = none) →
    ∀ x ∈ elems "input" out, x.getStr "type" ≠ some "reasoning"
  /-- Any other item has no private state and no id, but for an approval that opened. -/
  sent : ∀ a r os read out, nativePrepare a r os read = some out →
    ∀ x ∈ elems "input" out, Sent read ((nativeSlots a r).zip os) x
  /-- The items sent are the client's, in their order. -/
  input : ∀ a r os read out, nativePrepare a r os read = some out →
    Each (Becomes a read ((nativeSlots a r).zip os)) (elems "input" (uniq r)) (elems "input" out)
  /-- The rest of the request is as it was, and has no private state. -/
  rest : ∀ a r os read out, nativePrepare a r os read = some out → Distinct out ∧
    (∀ k, k ∉ ["store", "input"] → get k out = get k (uniq r)) ∧
    ¬ Private (object (without ["input"] out)) ∧
    ∀ t, get "input" out = some (.str t) → get "input" (uniq r) = some (.str t) ∧ ¬ Private (.str t)
  /-- An envelope that opens gives the item back whole: what was sealed over what is shown. -/
  returns : ∀ a r host read out v m t p held, nativePrepare a r ((nativeSlots a r).map host) read = some out →
    v ∈ elems "input" (uniq r) → members v = some m → typeOf m = "reasoning" →
    getStr "encrypted_content" m = "provant:native-v1:" ++ t → '\r' ∉ t.toList ∧ '\n' ∉ t.toList →
    host ⟨.native, canon (object (without ["encrypted_content", "status"] m)), t⟩ = some p →
    (read p).bind members = some held → getStr "encrypted_content" held ≠ "" →
    (∀ e, get "status" m = some e → ∃ w, get "status" held = some w ∧ Json.same e w = true) →
    ∃ x, object x ∈ elems "input" out ∧
      ∀ k, get k x = (get k held).or (get k (bound m))
  /-- A request is refused for no other reason: reasoning that does not open is left out. -/
  accepts : ∀ a r host read, (∀ v, get "store" (uniq r) = some v → v = .bool false) →
    isSet "previous_response_id" (uniq r) = false → isSet "conversation" (uniq r) = false →
    ¬ Private (object (without ["input"] (uniq r))) →
    ((∃ t, get "input" (uniq r) = some (.str t) ∧ ¬ Private (.str t)) ∨
      (∃ is, get "input" (uniq r) = some (.arr is) ∧
        ∀ v ∈ is.toList, ∃ m, members v = some m ∧ Fine a host m) ∧
      (a = true → (approvals (nativeSlots a r)).length ≤ 256)) →
    ∃ out, nativePrepare a r ((nativeSlots a r).map host) read = some out
  /-- State of the gateway in the clear refuses the request. -/
  clear : ∀ r, routeSlots r = none ↔
    ∃ k ∈ ["messages", "input"], ∃ v ∈ elems k (uniq r), ∃ m, members v = some m ∧ Clear m
  /-- A request is accepted when all its seals opened, and only then. -/
  opens : ∀ r os, (routeOpen r os).isSome = true ↔
    ∃ (ss : List Impl.Edge.Sealed) (ps : List String), routeSlots r = some ss ∧ ps.length = ss.length ∧
      ps.map some <+: os
  /-- No route and no block of a reasoning item is sent that did not come out of a seal. -/
  opened : ∀ r os ss out, routeSlots r = some ss → routeOpen r os = some out → ∀ k ∈ ["messages", "input"],
    ∀ x ∈ elems k out, ∀ m, members x = some m → Opened (ss.zip os) m
  /-- All else of the items, and of the request, is as it was. -/
  continued : ∀ r os ss out, routeSlots r = some ss → routeOpen r os = some out → Distinct out ∧
    (∀ k, k ∉ ["messages", "input"] → get k out = get k (uniq r)) ∧
    ∀ k ∈ ["messages", "input"], Each (Continues (ss.zip os)) (elems k (uniq r)) (elems k out)
  /-- No spelling of a reserved name passes; the model does by its exact name only. -/
  reserved : ∀ r, reservedField r = false ↔ ∀ m ∈ r, m.1 = "model" ∨
    m.1.map lower ∉ ["model", "provider", "user", "safety_identifier", "account", "payer", "pricing_version",
      "price_books", "settlement", "attributes", "gateway_secret", "deployment", "base_url", "api_key",
      "authorization"]
  single : ∀ r, singleCandidate r = true ↔ ∀ m ∈ r,
    m.1.map lower ∈ ["n", "best_of", "candidate_count"] → m.2 = .num 1 0
  /-- An identity is a value of the authorized caller, and not empty. -/
  identity : ∀ user account attributes authorized s v,
    identityOf user account attributes authorized s = some v ↔ authorized = true ∧ v ≠ "" ∧
      match s with
      | .user => user = v
      | .account => account = v
      | .attribute name => attributes.lookup name = some v
  /-- The edits change nothing of the body but the options. -/
  keeps : ∀ w who es body out, applyEdits w who es body = some out →
    ∀ k, k.map fold ∉ writable w → get k out = get k body
  fixed : ∀ w who es body out, applyEdits w who es body = some out →
    ∀ k ∈ ["model", "messages", "input", "stream", "store", "tools", "provider", "max_tokens"],
      get k out = get k body
  /-- Of the objects some options stand in, nothing but the option. -/
  groups : ∀ w who es body out, applyEdits w who es body = some out →
    ∀ g n, (g, n) ∈ [("reasoning", "effort"), ("text", "verbosity")] →
      ∀ k, k.map fold ≠ n → get k (group g out) = get k (group g body)
  distinct : ∀ w who es body out, applyEdits w who es body = some out → Distinct body → Distinct out
  /-- An option without an edit is as it was, in every spelling. -/
  untouched : ∀ w who es body out key, applyEdits w who es body = some out → key ∈ writable false →
    (∀ e ∈ es, e.key ≠ key) → spellings w key out = spellings w key body
  /-- The last edit of an option decides it: no other spelling is left beside its value. -/
  last : ∀ w who before e after body out, applyEdits w who (before ++ e :: after) body = some out →
    (∀ x ∈ after, x.key ≠ e.key) →
    ∃ was, applyEdits w who before body = some was ∧ Settled w who e was out
  /-- An identity is the authorized one, or the request is refused: what the client sent is not read. -/
  authorized : ∀ w who es body out, applyEdits w who es body = some out →
    ∀ e ∈ es, ¬ (w = true ∧ e.key ∈ ["frequency_penalty", "presence_penalty", "seed"]) →
      ∀ s o, e.change = .identity s o → ∃ v, (who s).or (o.bind who) = some v
  /-- The edits refuse a body for no other reason, but that an option's object is none. -/
  edits : ∀ w who es body, (∀ e ∈ es, e.key ∈ writable false ∧
      ∀ s o, e.change = .identity s o → ∃ v, (who s).or (o.bind who) = some v) →
    (w = true → ∀ g ∈ ["reasoning", "text"], isSet g body = true → ∃ ms, get g body = some (.obj ms)) →
    ∃ out, applyEdits w who es body = some out
  /-- The model is the deployment's, no provider is named, a stream is asked for by `true` alone. -/
  pass : ∀ model r, Distinct (passBody model r) ∧ ∀ k, get k (passBody model r) =
    if k = "model" then some (.str model) else if k = "provider" then none
    else if k = "stream" ∧ get k (uniq r) ≠ some (.bool true) then none else get k (uniq r)

/-! ## Members -/

theorem toList_ofList : ∀ ms : Members, (Json.Members.ofList ms).toList = ms
  | [] => rfl
  | (k, v) :: t => by simp [Json.Members.ofList, Json.Members.toList, toList_ofList t]

theorem object_eq (ms : Members) : object ms = .obj (Json.Members.ofList ms) := by
  unfold object
  congr 1
  induction ms with
  | nil => rfl
  | cons m t ih => simp [Json.Members.ofList, ih]

theorem items_toList : ∀ xs : List Json, (Json.Items.ofList xs).toList = xs
  | [] => rfl
  | x :: t => by simp [Json.Items.ofList, Json.Items.toList, items_toList t]

theorem array_eq (xs : List Json) : array xs = .arr (Json.Items.ofList xs) := by
  unfold array
  congr 1
  induction xs with
  | nil => rfl
  | cons x t ih => simp [Json.Items.ofList, ih]

@[simp] theorem get_nil (k : String) : get k [] = none := rfl

theorem get_cons (k a : String) (v : Json) (t : Members) :
    get k ((a, v) :: t) = if a = k then some v else get k t := rfl

theorem get_mem {k : String} {v : Json} : ∀ {ms : Members}, get k ms = some v → (k, v) ∈ ms
  | [], h => by simp at h
  | (a, w) :: t, h => by
    rw [get_cons] at h
    split at h
    · rename_i e; cases h; simp [e]
    · exact List.mem_cons_of_mem _ (get_mem h)

theorem get_none {k : String} : ∀ {ms : Members}, get k ms = none ↔ ∀ m ∈ ms, m.1 ≠ k
  | [] => by simp
  | (a, w) :: t => by
    by_cases e : a = k <;> simp [get_cons, e, get_none (ms := t)]

theorem mem_get {k : String} {v : Json} : ∀ {ms : Members}, Distinct ms → (k, v) ∈ ms → get k ms = some v
  | [], _, h => by simp at h
  | (a, w) :: t, d, h => by
    simp only [Distinct, List.map_cons, List.nodup_cons] at d
    rcases List.mem_cons.mp h with e | h
    · cases e; simp [get_cons]
    · have : a ≠ k := fun e => d.1 (e ▸ List.mem_map_of_mem (f := (·.1)) h)
      simp only [get_cons, this, ite_false]
      exact mem_get d.2 h

theorem get_filter {k : String} {p : String × Json → Bool} (hp : ∀ v, p (k, v) = true) :
    ∀ ms : Members, get k (ms.filter p) = get k ms
  | [] => rfl
  | (a, w) :: t => by
    by_cases e : a = k
    · subst e; simp [hp, get_cons]
    · by_cases q : p (a, w) = true <;> simp [q, get_cons, e, get_filter hp t]

theorem get_append (k : String) : ∀ xs ys : Members, get k (xs ++ ys) = (get k xs).or (get k ys)
  | [], ys => by simp
  | (a, w) :: t, ys => by by_cases e : a = k <;> simp [get_cons, e, get_append k t ys]

theorem mem_without {ks : List String} {ms : Members} {m : String × Json} :
    m ∈ without ks ms ↔ m ∈ ms ∧ m.1 ∉ ks := by
  simp [without]

theorem get_without (k : String) (ks : List String) (ms : Members) :
    get k (without ks ms) = if k ∈ ks then none else get k ms := by
  by_cases h : k ∈ ks
  · simp only [h, ite_true, get_none]
    intro m hm e
    exact (mem_without.mp hm).2 (e ▸ h)
  · simp only [h, ite_false]
    exact get_filter (by simp [h]) ms

theorem get_put (k k' : String) (v : Json) (ms : Members) :
    get k (put k' v ms) = if k = k' then some v else get k ms := by
  by_cases h : k = k'
  · simp [put, get_cons, h]
  · have h' : ¬ k' = k := fun e => h e.symm
    simp [put, get_cons, h, h', get_without]

theorem distinct_filter {p : String × Json → Bool} {ms : Members} (h : Distinct ms) : Distinct (ms.filter p) :=
  h.sublist (List.filter_sublist.map _)

theorem distinct_without {ks : List String} {ms : Members} (h : Distinct ms) : Distinct (without ks ms) :=
  distinct_filter h

theorem distinct_put {k : String} {v : Json} {ms : Members} (h : Distinct ms) : Distinct (put k v ms) := by
  simp only [Distinct, put, List.map_cons, List.nodup_cons]
  refine ⟨?_, distinct_without h⟩
  simp only [List.mem_map, not_exists, not_and]
  intro m hm e
  exact (mem_without.mp hm).2 (by simp [e])

/-- What `uniq` keeps, and the names it has seen. -/
theorem uniq_spec (ms : Members) :
    let r := ms.foldr (fun m (seen, out) => if seen.contains m.1 then (seen, out) else (seen.insert m.1, m :: out))
      ((∅ : Std.HashSet String), ([] : Members))
    (∀ k, r.1.contains k = true ↔ k ∈ ms.map (·.1)) ∧ (∀ k, k ∈ r.2.map (·.1) ↔ k ∈ ms.map (·.1)) ∧
      Distinct r.2 ∧ (Distinct ms → r.2 = ms) := by
  induction ms with
  | nil => simp [Distinct]
  | cons m t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [List.foldr_cons]
    generalize t.foldr _ _ = r at h1 h2 h3 h4 ⊢
    obtain ⟨seen, out⟩ := r
    simp only at h1 h2 h3 h4 ⊢
    by_cases c : seen.contains m.1 = true
    · have hm : m.1 ∈ t.map (·.1) := (h1 _).mp c
      simp only [c, ite_true]
      refine ⟨?_, ?_, h3, ?_⟩
      · intro k; simp only [h1, List.map_cons, List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ hm) id⟩
      · intro k; simp only [h2, List.map_cons, List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ hm) id⟩
      · intro d
        simp only [Distinct, List.map_cons, List.nodup_cons] at d
        exact absurd hm d.1
    · have hm : m.1 ∉ t.map (·.1) := fun h => c ((h1 _).mpr h)
      simp only [c, Bool.false_eq_true, ite_false]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, h1, List.map_cons, List.mem_cons]
        exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩
      · intro k; simp [h2]
      · simp only [Distinct, List.map_cons, List.nodup_cons, h2]
        exact ⟨hm, h3⟩
      · intro d
        simp only [Distinct, List.map_cons, List.nodup_cons] at d
        rw [h4 d.2]

theorem uniq_distinct (ms : Members) : Distinct (uniq ms) := (uniq_spec ms).2.2.1
theorem uniq_self {ms : Members} (h : Distinct ms) : uniq ms = ms := (uniq_spec ms).2.2.2 h

theorem members_distinct {j : Json} {ms : Members} (h : members j = some ms) : Distinct ms := by
  cases j <;> simp only [members, Option.some.injEq, reduceCtorEq] at h
  exact h ▸ uniq_distinct _

theorem members_object {ms : Members} (h : Distinct ms) : members (object ms) = some ms := by
  simp [object_eq, members, toList_ofList, uniq_self h]

/-! ## Private state -/

theorem privateText_iff (s : String) : privateText s = true ↔ Private (.str s) := by
  simp only [privateText, Bool.and_eq_true, Bool.or_eq_true, String.contains_string_iff]
  constructor
  · rintro ⟨-, h | h⟩
    · exact .text (by simp) h
    · exact .text (by simp) h
  · intro h
    cases h with
    | text hm hi =>
      rename_i m
      have hp : "provant:".toList <:+: m.toList := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact ⟨[], ['{'], by decide⟩
        · exact ⟨[], "native-v1:".toList, by decide⟩
      refine ⟨hp.trans hi, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact .inl hi
      · exact .inr hi

/-- A member that makes its object private. -/
def Marked (k : String) (v : Json) : Prop := privateMember k v = true ∨ k ≠ "parameters" ∧ Private v

theorem private_obj (ms : Json.Members) : Private (.obj ms) ↔ ∃ m ∈ ms.toList, Marked m.1 m.2 := by
  constructor
  · intro h
    cases h with
    | type hm ht => exact ⟨_, hm, .inl (by simp only [privateMember, privateTypes]; simp_all)⟩
    | name hm hk => exact ⟨_, hm, .inl (by simp only [privateMember, privateNames]; simp_all)⟩
    | member hm hk hv => exact ⟨_, hm, .inr ⟨hk, hv⟩⟩
  · rintro ⟨⟨k, v⟩, hm, h | ⟨hk, hv⟩⟩
    · simp only [privateMember, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
      rcases h with h | ⟨rfl, h⟩
      · exact .name hm h
      · cases v <;> simp only [Bool.false_eq_true, List.contains_iff_mem] at h
        exact .type hm h
    · exact .member hm hk hv

theorem private_arr (xs : Json.Items) : Private (.arr xs) ↔ ∃ x ∈ xs.toList, Private x :=
  ⟨fun h => by cases h with | element hm hx => exact ⟨_, hm, hx⟩, fun ⟨_, hm, hx⟩ => .element hm hx⟩

/-- What is left to look at has private state in it. -/
def Task : Impl.Json.Task → Prop
  | .val j => Private j
  | .items _ is => ∃ x ∈ is.toList, Private x
  | .members _ ms => ∃ m ∈ ms.toList, Marked m.1 m.2

theorem task_cons (t : Impl.Json.Task) (ts : List Impl.Json.Task) :
    (∃ x ∈ t :: ts, Task x) ↔ Task t ∨ ∃ x ∈ ts, Task x := by simp

theorem task_items (f : Bool) (h : Json) (t : Json.Items) :
    Task (.items f (.cons h t)) ↔ Task (.val h) ∨ Task (.items false t) := by
  simp [Task, Json.Items.toList]

theorem task_members (f : Bool) (k : String) (v : Json) (t : Json.Members) :
    Task (.members f (.cons k v t)) ↔ (privateMember k v = true ∨ k ≠ "parameters" ∧ Task (.val v)) ∨
      Task (.members false t) := by
  simp [Task, Marked, Json.Members.toList, or_and_right, exists_or]

theorem privateRun_iff (ts : List Impl.Json.Task) : privateRun ts = true ↔ ∃ t ∈ ts, Task t := by
  fun_induction privateRun ts with
  | case1 => simp
  | case2 s ts ih => rw [task_cons, Bool.or_eq_true, ih, privateText_iff]; rfl
  | case3 is ts ih => rw [ih, task_cons, task_cons]; exact or_congr_left (private_arr is).symm
  | case4 ms ts ih => rw [ih, task_cons, task_cons]; exact or_congr_left (private_obj ms).symm
  | case5 ts ih => rw [ih, task_cons]; exact ⟨.inr, fun h => h.elim (fun h => by cases h) id⟩
  | case6 b ts ih => rw [ih, task_cons]; exact ⟨.inr, fun h => h.elim (fun h => by cases h) id⟩
  | case7 m e ts ih => rw [ih, task_cons]; exact ⟨.inr, fun h => h.elim (fun h => by cases h) id⟩
  | case8 l ts ih => rw [ih, task_cons]; exact ⟨.inr, fun h => h.elim (fun h => by cases h) id⟩
  | case9 f ts ih => rw [ih, task_cons]; simp [Task, Json.Items.toList]
  | case10 f h t ts ih => rw [ih, task_cons, task_cons, task_cons, task_items, or_assoc]
  | case11 f ts ih => rw [ih, task_cons]; simp [Task, Json.Members.toList]
  | case12 f k v t ts h => rw [task_cons, task_members]; simp [h]
  | case13 f v t ts h ih => rw [ih, task_cons, task_cons, task_members]; simp [h]
  | case14 f k v t ts h hk ih => rw [ih, task_cons, task_cons, task_cons, task_members]; simp [h, hk, or_assoc]

theorem privateInput_iff (j : Json) : privateInput j = true ↔ Private j := by
  simp [privateInput, privateRun_iff, Task]

/-! ## Native history -/

theorem cut_iff {p s t : String} : cut p s = some t ↔ s = p ++ t := by
  have key : ∀ {t}, cut p s = some t → s = p ++ t := by
    intro t h
    simp only [cut, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact String.eq_append_of_dropPrefix?_string_eq_some hr
  refine ⟨key, fun e => ?_⟩
  cases h : cut p s with
  | some u => rw [key h, String.append_right_inj] at e; rw [e]
  | none =>
    simp only [cut, Option.map_eq_none_iff] at h
    rw [String.dropPrefix?_eq_dropPrefix?_toSlice, String.Slice.dropPrefix?_eq_none_iff] at h
    have : s.startsWith p = true := by
      rw [String.startsWith_string_iff, e, String.toList_append]
      exact List.prefix_append _ _
    rw [← String.startsWith_toSlice, h] at this
    exact absurd this (by simp)

theorem prefix_iff {p s : String} : p.toList <+: s.toList ↔ ∃ t, s = p ++ t := by
  constructor
  · rintro ⟨l, h⟩
    exact ⟨String.ofList l, String.toList_inj.mp (by simp [h])⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t.toList, by simp⟩

theorem cut_none {p s : String} : cut p s = none ↔ ¬ p.toList <+: s.toList := by
  rw [prefix_iff]
  cases h : cut p s with
  | none => simp only [true_iff]; rintro ⟨t, e⟩; rw [cut_iff.mpr e] at h; cases h
  | some t => simp only [reduceCtorEq, false_iff, Classical.not_not]; exact ⟨t, cut_iff.mp h⟩

theorem oneLine_iff (s : String) : oneLine s = true ↔ '\r' ∉ s.toList ∧ '\n' ∉ s.toList := by
  simp only [oneLine, String.all_bool_eq, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨fun h => ⟨fun hm => (h _ hm).1 rfl, fun hm => (h _ hm).2 rfl⟩,
    fun h c hc => ⟨fun e => h.1 (e ▸ hc), fun e => h.2 (e ▸ hc)⟩⟩

/-- The members an envelope is bound to are those of the normal form. -/
theorem bound_norm (m : Members) :
    object (bound m) = (object (without ["encrypted_content", "status"] m)).norm := by
  have h : (fun x : String × Json => (x.1, x.2.normI)) = fun x => (x.1, x.2.norm) := by
    funext x; rw [Json.normI_eq]
  rw [object_eq, object_eq, Json.norm, Json.normMembers_eq, Json.insAll_eq_sortL, toList_ofList, bound,
    Json.sortFirst_eq, h]

theorem bound_canon (m : Members) : escaped (Impl.Json.compactL (object (bound m))) =
    canon (object (without ["encrypted_content", "status"] m)) := by
  rw [bound_norm, canon, Json.normI_eq]

theorem bound_distinct (m : Members) : Distinct (bound m) := by
  rw [bound, Json.sortFirst_eq, Json.sortL]
  exact ((List.mergeSort_perm _ _).map _).nodup_iff.mpr (Json.dedupL_nodup [] _).1

theorem get_over (k : String) (held ms : Members) : get k (over held ms) = (get k held).or (get k ms) := by
  rw [over, get_append, get_without]
  by_cases h : k ∈ held.map (·.1)
  · obtain ⟨m, hm, e⟩ := List.mem_map.mp h
    cases hg : get k held with
    | none => exact absurd e (get_none.mp hg m hm)
    | some v => simp [h]
  · have hg : get k held = none := get_none.mpr fun m hm e => h (List.mem_map.mpr ⟨m, hm, e⟩)
    simp [h, hg]

theorem over_distinct {held ms : Members} (h1 : Distinct held) (h2 : Distinct ms) : Distinct (over held ms) := by
  unfold Distinct over
  rw [List.map_append, List.nodup_append]
  refine ⟨distinct_without h2, h1, ?_⟩
  intro a ha b hb e
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  exact (mem_without.mp hm).2 (e ▸ hb)

theorem slot_iff {a : Bool} {m : Members} {s : Impl.Edge.Sealed} : nativeSlot a m = some s ↔
    s.key = .native ∧ oneLine s.text = true ∧
    (typeOf m = "reasoning" ∧ getStr "encrypted_content" m = "provant:native-v1:" ++ s.text ∧
        s.aad = canon (object (without ["encrypted_content", "status"] m)) ∨
      typeOf m ≠ "reasoning" ∧ ∃ f, approvalIn (typeOf m) = some f ∧ aliased a f m = true ∧
        getStr f m = "apv_pv1_" ++ s.text ∧ s.aad = "apv_pv1_" ∧ s.text.utf8ByteSize ≤ 1536) := by
  obtain ⟨key, aad, text⟩ := s
  by_cases h : typeOf m = "reasoning"
  · simp only [nativeSlot, sealedText, envelope, h, ite_true, Option.map_eq_some_iff,
      Option.filter_eq_some_iff, cut_iff, bound_canon, Impl.Edge.Sealed.mk.injEq]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl, rfl, rfl⟩; exact ⟨rfl, h2, .inl ⟨trivial, h1, rfl⟩⟩
    · rintro ⟨rfl, h2, ⟨-, h1, rfl⟩ | ⟨h', -⟩⟩
      · exact ⟨text, ⟨h1, h2⟩, rfl, rfl, rfl⟩
      · exact absurd rfl h'
  · simp only [nativeSlot, sealedText, h, ite_false, Option.map_eq_some_iff, Impl.Edge.Sealed.mk.injEq,
      false_and, false_or, ne_eq, not_false_eq_true, true_and]
    cases hf : approvalIn (typeOf m) with
    | none => simp
    | some f =>
      by_cases ha : aliased a f m = true
      · simp only [ha, ite_true, Option.filter_eq_some_iff, cut_iff, approvalPrefix, Bool.and_eq_true,
          decide_eq_true_eq]
        constructor
        · rintro ⟨t, ⟨h1, h2, h3⟩, rfl, rfl, rfl⟩
          exact ⟨rfl, h3, f, rfl, ha, h1, rfl, h2⟩
        · rintro ⟨rfl, h3, g, hg, -, h1, rfl, h2⟩
          cases hg; exact ⟨text, ⟨h1, h2, h3⟩, rfl, rfl, rfl⟩
      · simp only [ha, Bool.false_eq_true, ite_false, reduceCtorEq, false_and, exists_false, false_iff]
        rintro ⟨-, -, g, hg, h', -⟩
        cases hg; exact ha h'

theorem aliased_prefix {a : Bool} {f t : String} {m : Members} (h : getStr f m = "apv_pv1_" ++ t) :
    aliased a f m = true := by
  have hs : (getStr f m).startsWith approvalPrefix = true :=
    String.startsWith_string_iff.mpr (prefix_iff.mpr ⟨t, h⟩)
  have hg : isSet f m = true := by
    unfold getStr at h
    unfold isSet
    cases hv : get f m with
    | none => rw [hv] at h; exact absurd (congrArg String.toList h) (by simp)
    | some v => cases v <;> first | rfl | (rw [hv] at h; exact absurd (congrArg String.toList h) (by simp [Json.str?]))
  simp [aliased, hg, hs]

theorem sealing_iff {a : Bool} {m : Members} {s : Impl.Edge.Sealed} : nativeSlot a m = some s ↔ Sealing m s := by
  rw [slot_iff, oneLine_iff]
  unfold Sealing
  constructor
  · rintro ⟨h1, h2, h | ⟨h3, f, h4, -, h5⟩⟩
    · exact ⟨h1, h2, .inl h⟩
    · exact ⟨h1, h2, .inr ⟨h3, f, h4, h5⟩⟩
  · rintro ⟨h1, h2, h | ⟨h3, f, h4, h5⟩⟩
    · exact ⟨h1, h2, .inl h⟩
    · exact ⟨h1, h2, .inr ⟨h3, f, h4, aliased_prefix h5.1, h5⟩⟩

theorem original_iff (m held : Members) : original m held = true ↔ getStr "encrypted_content" held ≠ "" ∧
    ∀ e, get "status" m = some e → ∃ w, get "status" held = some w ∧ Json.same e w = true := by
  unfold original
  cases h1 : get "status" m <;> cases h2 : get "status" held <;> simp [Json.sameI_eq]

theorem aliased_iff (a : Bool) (f : String) (m : Members) : aliased a f m = false ↔
    (isSet f m = true → a = false ∧ ¬ "apv_pv1_".toList <+: (getStr f m).toList) := by
  unfold aliased approvalPrefix
  cases isSet f m <;> cases a <;> simp

/-- What becomes of an item, `p` being what its seal opened to. -/
theorem fate {a : Bool} {read : String → Option Json} {opened : List (Impl.Edge.Sealed × Option String)}
    {v : Json} {m : Members} {p : Option String} (hv : members v = some m)
    (hp : ∀ q, p = some q → ∃ s, nativeSlot a m = some s ∧ (s, some q) ∈ opened) :
    match nativeFate a read m p with
    | .send x => Becomes a read opened v (some x)
    | .drop => Becomes a read opened v none
    | .refuse => True := by
  have dm := members_distinct hv
  by_cases ht : typeOf m = "reasoning"
  · simp only [nativeFate, ht, ite_true]
    cases hh : (p.bind read).bind members with
    | none => exact .dropped hv ht
    | some held =>
      by_cases ho : original m held = true
      · simp only [ho, ite_true]
        obtain ⟨j, hj, hm⟩ := Option.bind_eq_some_iff.mp hh
        obtain ⟨q, rfl, hr⟩ := Option.bind_eq_some_iff.mp hj
        obtain ⟨s, hs, hq⟩ := hp q rfl
        rw [slot_iff] at hs
        obtain ⟨hk, -, ⟨-, -, haad⟩ | ⟨h, -⟩⟩ := hs
        · refine .original hv ht hq ⟨held, bound m, by simp [hr, hm], ((original_iff m held).mp ho).1, hk, ?_,
            fun k => get_over k held _⟩ (over_distinct (members_distinct hm) (bound_distinct m))
          rw [haad, ← bound_canon, Impl.Json.compactL_eq]
        · exact absurd ht h
      · simp only [ho, Bool.false_eq_true, ite_false]
        exact .dropped hv ht
  · simp only [nativeFate, ht, ite_false]
    by_cases hx : privateInput (object m) = true
    · simp [hx]
    · have hx' : ¬ Private (object m) := fun h => hx ((privateInput_iff _).mpr h)
      simp only [hx, Bool.false_eq_true, ite_false]
      cases hf : approvalIn (typeOf m) with
      | none => exact .own hv ht hx' (by simp [hf])
      | some f =>
        by_cases ha : aliased a f m = true
        · simp only [ha, ite_true]
          cases p with
          | none => trivial
          | some q =>
            by_cases hq : q = "" ∨ 1024 < q.utf8ByteSize
            · simp [hq]
            · simp only [hq, ite_false]
              obtain ⟨s, hs, hq'⟩ := hp q rfl
              rw [slot_iff] at hs
              obtain ⟨hk, -, ⟨h, -⟩ | ⟨-, g, hg, -, h1, h2, -⟩⟩ := hs
              · exact absurd h ht
              · rw [hf] at hg; cases hg
                exact .approval hv ht hx' hf hq' hk h2 h1 (fun e => hq (.inl e)) (by omega)
        · have ha' := (aliased_iff a f m).mp (by simpa using ha)
          simp only [ha, Bool.false_eq_true, ite_false]
          by_cases hc : (a && typeOf m != "mcp_call") = true
          · simp [hc]
          · simp only [hc, Bool.false_eq_true, ite_false]
            refine .own hv ht hx' fun g hg => ?_
            rw [hf] at hg; cases hg
            refine ⟨fun e => ?_, ha'⟩
            simpa [e] using hc

/-- The slots of a list of items. -/
def slotsOf (a : Bool) (vs : List Json) : List Impl.Edge.Sealed :=
  vs.filterMap fun v => (members v).bind (nativeSlot a)

theorem nativeScan_eq (a : Bool) : ∀ (is : Json.Items) (ss : List Impl.Edge.Sealed),
    nativeScan a is ss = ss.reverse ++ slotsOf a is.toList
  | .nil, ss => by simp [nativeScan, slotsOf, Json.Items.toList]
  | .cons v t, ss => by
    rw [nativeScan, nativeScan_eq a t]
    cases h : (members v).bind (nativeSlot a) <;> simp [slotsOf, Json.Items.toList, h]

theorem slots_eq (a : Bool) (r : Members) : nativeSlots a r = slotsOf a (elems "input" (uniq r)) := by
  simp [nativeSlots, nativeScan_eq, elems]

theorem walk {a : Bool} {read : String → Option Json} {opened : List (Impl.Edge.Sealed × Option String)} :
    ∀ (is : Json.Items) (os : List (Option String)) (names : Std.HashSet String) (done r : List Json),
      (∀ e ∈ (slotsOf a is.toList).zip os, e ∈ opened) → nativeWalk a read is os names done = some r →
      ∃ xs, r = done.reverse ++ xs ∧ Each (Becomes a read opened) is.toList xs
  | .nil, os, names, done, r, _, h => by
    simp only [nativeWalk, Option.some.injEq] at h
    exact ⟨[], by simp [h], .nil⟩
  | .cons v t, os, names, done, r, ho, h => by
    rw [nativeWalk] at h
    cases hv : members v with
    | none => simp [hv] at h
    | some m =>
      have hslot : (nativeSlot a m).isSome = (sealedText a m).isSome := by simp [nativeSlot]
      have key : (∀ q, (if (sealedText a m).isSome = true then os.head?.join else none) = some q →
            ∃ s, nativeSlot a m = some s ∧ (s, some q) ∈ opened) ∧
          (∀ e ∈ (slotsOf a t.toList).zip (if (sealedText a m).isSome = true then os.tail else os), e ∈ opened) := by
        simp only [slotsOf, Json.Items.toList, List.filterMap_cons, hv, Option.bind_some] at ho
        rw [← hslot]
        cases hs : nativeSlot a m with
        | none => simp only [hs] at ho; exact ⟨by simp, by simpa [slotsOf] using ho⟩
        | some s =>
          simp only [hs] at ho
          cases os with
          | nil => exact ⟨by simp, by simp⟩
          | cons o os =>
            simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at ho
            refine ⟨fun q hq => ⟨s, rfl, ?_⟩, by simpa [slotsOf] using ho.2⟩
            have : o = some q := by simpa using hq
            exact this ▸ ho.1
      simp only [hv] at h
      generalize (if (sealedText a m).isSome = true then os.head?.join else none) = p at h key
      generalize (if (sealedText a m).isSome = true then os.tail else os) = os' at h key
      generalize (if (a && typeOf m != "reasoning") = true then p.elim names names.insert else names) = names' at h
      by_cases hn : 256 < names'.size
      · simp [hn] at h
      · simp only [hn, ite_false] at h
        have hf := fate (read := read) hv key.1
        cases hd : nativeFate a read m p with
        | refuse => simp [hd] at h
        | drop =>
          simp only [hd] at h hf
          obtain ⟨xs, hr, he⟩ := walk t _ _ _ _ key.2 h
          exact ⟨xs, hr, .drop hf he⟩
        | send x =>
          simp only [hd] at h hf
          obtain ⟨xs, hr, he⟩ := walk t _ _ _ _ key.2 h
          exact ⟨x :: xs, by simp [hr], .send hf he⟩

theorem field_object (k : String) : ∀ ms : Members, (object ms).field? k = get k ms := by
  intro ms
  rw [object_eq]
  induction ms with
  | nil => rfl
  | cons m t ih =>
    obtain ⟨a, v⟩ := m
    simp only [Json.field?, Json.Members.ofList, Json.Members.get?, get_cons] at ih ⊢
    rw [ih]

theorem private_object (ms : Members) : Private (object ms) ↔ ∃ m ∈ ms, Marked m.1 m.2 := by
  rw [object_eq, private_obj, toList_ofList]

theorem isSet_congr {k : String} {xs ys : Members} (h : get k xs = get k ys) : isSet k xs = isSet k ys := by
  unfold isSet; rw [h]

theorem elems_array {k : String} {ms : Members} {xs : List Json} (h : get k ms = some (array xs)) :
    elems k ms = xs := by
  simp [elems, listOf, h, array_eq, items_toList]

theorem prepare_inv {a : Bool} {r out : Members} {os : List (Option String)} {read : String → Option Json}
    (h : nativePrepare a r os read = some out) :
    isSet "previous_response_id" (uniq r) = false ∧ isSet "conversation" (uniq r) = false ∧
    ¬ Private (object (without ["input"] (uniq r))) ∧
    ((∃ t, get "input" (uniq r) = some (.str t) ∧ ¬ Private (.str t) ∧
        out = put "store" (.bool false) (uniq r)) ∨
      ∃ is xs, get "input" (uniq r) = some (.arr is) ∧ nativeWalk a read is os ∅ [] = some xs ∧
        out = put "store" (.bool false) (put "input" (array xs) (uniq r))) := by
  simp only [nativePrepare] at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := hc
    refine ⟨h1, h2, fun hp => ?_, ?_⟩
    · rw [(privateInput_iff _).mpr hp] at h3; cases h3
    · split at h
      · rename_i t ht
        split at h
        · cases h
        · rename_i hx
          cases h
          exact .inl ⟨t, ht, fun hp => hx ((privateText_iff t).mpr hp), rfl⟩
      · rename_i is hi
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨xs, hw, rfl⟩ := h
        exact .inr ⟨is, xs, hi, hw, rfl⟩
      · cases h

theorem not_private_store {ms : Members} (h : ¬ Private (object (without ["input"] ms))) :
    ¬ Private (object (without ["input"] (put "store" (.bool false) ms))) := by
  rw [private_object] at h ⊢
  rintro ⟨m, hm, hk⟩
  obtain ⟨hm, hi⟩ := mem_without.mp hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rcases hk with hk | ⟨-, hk⟩
    · exact absurd hk (by decide)
    · cases hk
  · exact h ⟨m, mem_without.mpr ⟨(mem_without.mp hm).1, hi⟩, hk⟩

theorem without_put (k : String) (v : Json) (ms : Members) : without [k] (put k v ms) = without [k] ms := by
  simp [without, put]

theorem prepare_rest {a : Bool} {r out : Members} {os : List (Option String)} {read : String → Option Json}
    (h : nativePrepare a r os read = some out) :
    Distinct out ∧ get "store" out = some (.bool false) ∧ isSet "previous_response_id" out = false ∧
    isSet "conversation" out = false ∧ (∀ k, k ∉ ["store", "input"] → get k out = get k (uniq r)) ∧
    ¬ Private (object (without ["input"] out)) ∧
    ∀ t, get "input" out = some (.str t) → get "input" (uniq r) = some (.str t) ∧ ¬ Private (.str t) := by
  obtain ⟨h1, h2, h3, ⟨t, ht, hx, rfl⟩ | ⟨is, xs, hi, -, rfl⟩⟩ := prepare_inv h
  · refine ⟨distinct_put (uniq_distinct r), by simp [get_put], ?_, ?_, ?_, not_private_store h3, ?_⟩
    · rw [← h1]; exact isSet_congr (by simp [get_put])
    · rw [← h2]; exact isSet_congr (by simp [get_put])
    · intro k hk; simp_all [get_put]
    · intro u hu; simp only [get_put, ht, String.reduceEq, ite_false, Option.some.injEq, Json.str.injEq] at hu
      subst hu; exact ⟨ht, hx⟩
  · refine ⟨distinct_put (distinct_put (uniq_distinct r)), by simp [get_put], ?_, ?_, ?_, ?_, ?_⟩
    · rw [← h1]; exact isSet_congr (by simp [get_put])
    · rw [← h2]; exact isSet_congr (by simp [get_put])
    · intro k hk; simp_all [get_put]
    · exact not_private_store (by rwa [without_put])
    · intro u hu; simp [get_put, array_eq] at hu

theorem prepare_input {a : Bool} {r out : Members} {os : List (Option String)} {read : String → Option Json}
    (h : nativePrepare a r os read = some out) :
    Each (Becomes a read ((nativeSlots a r).zip os)) (elems "input" (uniq r)) (elems "input" out) := by
  obtain ⟨-, -, -, ⟨t, ht, -, rfl⟩ | ⟨is, xs, hi, hw, rfl⟩⟩ := prepare_inv h
  · have h1 : elems "input" (uniq r) = [] := by simp [elems, listOf, ht, Json.Items.toList]
    have h2 : elems "input" (put "store" (.bool false) (uniq r)) = [] := by
      simp [elems, listOf, get_put, ht, Json.Items.toList]
    rw [h1, h2]; exact .nil
  · have h1 : elems "input" (uniq r) = is.toList := by simp [elems, listOf, hi]
    have h2 : elems "input" (put "store" (.bool false) (put "input" (array xs) (uniq r))) = xs :=
      elems_array (by simp [get_put])
    rw [h1, h2]
    obtain ⟨ys, hr, he⟩ := walk (opened := (nativeSlots a r).zip os) is os ∅ [] xs
      (by rw [slots_eq, h1]; exact fun _ => id) hw
    simpa [hr] using he

theorem Each.mem {R : Json → Option Json → Prop} {vs xs : List Json} (h : Each R vs xs) :
    ∀ x ∈ xs, ∃ v ∈ vs, R v (some x) := by
  induction h with
  | nil => simp
  | drop _ _ ih => intro x hx; obtain ⟨v, hv, hr⟩ := ih x hx; exact ⟨v, List.mem_cons_of_mem _ hv, hr⟩
  | send hr _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨v, hv, hr⟩ := ih x hx; exact ⟨v, List.mem_cons_of_mem _ hv, hr⟩

theorem typeOf_object {x : Members} (h : (object x).getStr "type" = some "reasoning") : typeOf x = "reasoning" := by
  rw [Json.getStr, field_object] at h
  simp [typeOf, getStr, h]

theorem approvalIn_cases {t f : String} (h : approvalIn t = some f) : f = "id" ∨ f = "approval_request_id" := by
  unfold approvalIn at h
  split at h <;> simp_all

theorem becomes_reasoning {a : Bool} {read : String → Option Json}
    {opened : List (Impl.Edge.Sealed × Option String)} {v x : Json}
    (h : Becomes a read opened v (some x)) (ht : x.getStr "type" = some "reasoning") :
    ∃ s p y, (s, some p) ∈ opened ∧ Original read s p y ∧ x = object y := by
  cases h with
  | original _ _ hs ho _ => exact ⟨_, _, _, hs, ho, rfl⟩
  | own hv h1 =>
    refine absurd ?_ h1
    have := typeOf_object ht
    simpa [typeOf, getStr, get_without] using this
  | approval hv h1 _ hf =>
    refine absurd ?_ h1
    have := typeOf_object ht
    rcases approvalIn_cases hf with rfl | rfl <;> simpa [typeOf, getStr, get_put, get_without] using this

theorem prepare_reasoning {a : Bool} {r out : Members} {os : List (Option String)}
    {read : String → Option Json} (h : nativePrepare a r os read = some out) :
    ∀ x ∈ elems "input" out, x.getStr "type" = some "reasoning" →
      ∃ s p y, (s, some p) ∈ (nativeSlots a r).zip os ∧ Original read s p y ∧ x = object y := by
  intro x hx ht
  obtain ⟨v, -, hr⟩ := (prepare_input h).mem x hx
  exact becomes_reasoning hr ht

theorem walk_host {a : Bool} {read : String → Option Json} {host : Impl.Edge.Sealed → Option String} :
    ∀ (is : Json.Items) (names : Std.HashSet String) (done r : List Json),
      nativeWalk a read is ((slotsOf a is.toList).map host) names done = some r → (∀ x ∈ done, x ∈ r) ∧
      ∀ v ∈ is.toList, ∀ m, members v = some m → ∀ x,
        nativeFate a read m ((nativeSlot a m).bind host) = .send x → x ∈ r
  | .nil, names, done, r, h => by
    simp only [nativeWalk, Option.some.injEq] at h
    subst h; simp [Json.Items.toList]
  | .cons v t, names, done, r, h => by
    rw [nativeWalk] at h
    cases hv : members v with
    | none => simp [hv] at h
    | some m =>
      have hslot : (sealedText a m).isSome = (nativeSlot a m).isSome := by simp [nativeSlot]
      have h1 : (if (sealedText a m).isSome = true then
          ((slotsOf a (Json.Items.cons v t).toList).map host).head?.join else none) = (nativeSlot a m).bind host := by
        rw [hslot]
        cases hs : nativeSlot a m <;> simp [slotsOf, Json.Items.toList, hv, hs]
      have h2 : (if (sealedText a m).isSome = true then ((slotsOf a (Json.Items.cons v t).toList).map host).tail
          else (slotsOf a (Json.Items.cons v t).toList).map host) = (slotsOf a t.toList).map host := by
        rw [hslot]
        cases hs : nativeSlot a m <;> simp [slotsOf, Json.Items.toList, hv, hs]
      simp only [hv, h1, h2] at h
      generalize (if (a && typeOf m != "reasoning") = true then
        ((nativeSlot a m).bind host).elim names names.insert else names) = names' at h
      by_cases hn : 256 < names'.size
      · simp [hn] at h
      · simp only [hn, ite_false] at h
        cases hd : nativeFate a read m ((nativeSlot a m).bind host) with
        | refuse => simp [hd] at h
        | drop =>
          simp only [hd] at h
          obtain ⟨g1, g2⟩ := walk_host t _ _ _ h
          refine ⟨g1, fun w hw m' hm' x hx => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw
          · rw [hv] at hm'; cases hm'; rw [hd] at hx; cases hx
          · exact g2 w hw m' hm' x hx
        | send y =>
          simp only [hd] at h
          obtain ⟨g1, g2⟩ := walk_host t _ _ _ h
          refine ⟨fun x hx => g1 x (List.mem_cons_of_mem _ hx), fun w hw m' hm' x hx => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw
          · rw [hv] at hm'; cases hm'; rw [hd] at hx; cases hx; exact g1 _ List.mem_cons_self
          · exact g2 w hw m' hm' x hx

theorem prepare_returns {a : Bool} {r out m held : Members} {host : Impl.Edge.Sealed → Option String}
    {read : String → Option Json} {v : Json} {t p : String}
    (h : nativePrepare a r ((nativeSlots a r).map host) read = some out) (hv : v ∈ elems "input" (uniq r))
    (hm : members v = some m) (ht : typeOf m = "reasoning")
    (he : getStr "encrypted_content" m = "provant:native-v1:" ++ t) (hl : '\r' ∉ t.toList ∧ '\n' ∉ t.toList)
    (ho : host ⟨.native, canon (object (without ["encrypted_content", "status"] m)), t⟩ = some p)
    (hr : (read p).bind members = some held) (hc : getStr "encrypted_content" held ≠ "")
    (hs : ∀ e, get "status" m = some e → ∃ w, get "status" held = some w ∧ Json.same e w = true) :
    object (over held (bound m)) ∈ elems "input" out := by
  obtain ⟨-, -, -, ⟨u, hu, -, rfl⟩ | ⟨is, xs, hi, hw, rfl⟩⟩ := prepare_inv h
  · simp [elems, listOf, hu, Json.Items.toList] at hv
  · have h1 : elems "input" (uniq r) = is.toList := by simp [elems, listOf, hi]
    have h2 : elems "input" (put "store" (.bool false) (put "input" (array xs) (uniq r))) = xs :=
      elems_array (by simp [get_put])
    rw [slots_eq, h1] at hw
    rw [h2]
    refine (walk_host is ∅ [] xs hw).2 v (h1 ▸ hv) m hm _ ?_
    have hslot : nativeSlot a m =
        some ⟨.native, canon (object (without ["encrypted_content", "status"] m)), t⟩ :=
      slot_iff.mpr ⟨rfl, (oneLine_iff t).mpr hl, .inl ⟨ht, he, rfl⟩⟩
    obtain ⟨j, hj, hjm⟩ := Option.bind_eq_some_iff.mp hr
    simp only [nativeFate, ht, ite_true, hslot, Option.bind_some, ho, hj, hjm]
    rw [(original_iff m held).mpr ⟨hc, hs⟩]
    rfl

theorem fate_fine {a : Bool} {read : String → Option Json} {host : Impl.Edge.Sealed → Option String} {m : Members}
    (h : Fine a host m) : nativeFate a read m ((nativeSlot a m).bind host) ≠ .refuse := by
  by_cases ht : typeOf m = "reasoning"
  · simp only [nativeFate, ht, ite_true]
    split
    · simp
    · split <;> simp
  · obtain ⟨hx, hf⟩ := h.resolve_left ht
    have hx' : privateInput (object m) = false := by
      cases hc : privateInput (object m) with
      | false => rfl
      | true => exact absurd ((privateInput_iff _).mp hc) hx
    simp only [nativeFate, ht, ite_false, hx', Bool.false_eq_true]
    cases hi : approvalIn (typeOf m) with
    | none => simp
    | some f =>
      rcases hf f hi with ⟨s, p, hs, hp, hne, hle⟩ | ⟨h1, h2⟩
      · have ha : aliased a f m = true := by
          obtain ⟨-, -, ⟨h, -⟩ | ⟨-, g, hg, hr, -⟩⟩ := hs
          · exact absurd h ht
          · rw [hi] at hg; cases hg; exact aliased_prefix hr
        have hq : ¬ (p = "" ∨ 1024 < p.utf8ByteSize) := by
          rintro (h | h)
          · exact hne h
          · omega
        simp [ha, sealing_iff.mpr hs, hp, hq]
      · have hb : (a && typeOf m != "mcp_call") = false := by
          cases a with
          | false => rfl
          | true => simp [h2 rfl]
        simp [(aliased_iff a f m).mpr h1, hb]

theorem walk_accepts {a : Bool} {read : String → Option Json} {host : Impl.Edge.Sealed → Option String} :
    ∀ (is : Json.Items) (names : Std.HashSet String) (done : List Json), names.size ≤ 256 →
      (a = true → names.size + (approvals (slotsOf a is.toList)).length ≤ 256) →
      (∀ v ∈ is.toList, ∃ m, members v = some m ∧ Fine a host m) →
      ∃ xs, nativeWalk a read is ((slotsOf a is.toList).map host) names done = some xs
  | .nil, _, _, _, _, _ => ⟨_, rfl⟩
  | .cons v t, names, done, hn, hc, h => by
    obtain ⟨m, hv, hm⟩ := h v List.mem_cons_self
    have ht := fun w hw => h w (List.mem_cons_of_mem _ hw)
    have hslot : (sealedText a m).isSome = (nativeSlot a m).isSome := by simp [nativeSlot]
    have h1 : (if (sealedText a m).isSome = true then
        ((slotsOf a (Json.Items.cons v t).toList).map host).head?.join else none) = (nativeSlot a m).bind host := by
      rw [hslot]
      cases hs : nativeSlot a m <;> simp [slotsOf, Json.Items.toList, hv, hs]
    have h2 : (if (sealedText a m).isSome = true then ((slotsOf a (Json.Items.cons v t).toList).map host).tail
        else (slotsOf a (Json.Items.cons v t).toList).map host) = (slotsOf a t.toList).map host := by
      rw [hslot]
      cases hs : nativeSlot a m <;> simp [slotsOf, Json.Items.toList, hv, hs]
    have h3 : slotsOf a (Json.Items.cons v t).toList = (nativeSlot a m).toList ++ slotsOf a t.toList := by
      cases hs : nativeSlot a m <;> simp [slotsOf, Json.Items.toList, hv, hs]
    have hnames : ∀ names', (if (a && typeOf m != "reasoning") = true then
        ((nativeSlot a m).bind host).elim names names.insert else names) = names' →
        names'.size ≤ 256 ∧ (a = true → names'.size + (approvals (slotsOf a t.toList)).length ≤ 256) := by
      rintro names' rfl
      rw [h3] at hc
      simp only [approvals, List.filter_append, List.length_append] at hc ⊢
      by_cases hr : (a && typeOf m != "reasoning") = true
      · have hr' := hr
        simp only [Bool.and_eq_true, bne_iff_ne] at hr'
        have hc := hc hr'.1
        simp only [hr, ite_true]
        cases hs : nativeSlot a m with
        | none => simp only [Option.bind_none, Option.elim_none]; exact ⟨hn, fun _ => by omega⟩
        | some s =>
          have ha : s.aad = "apv_pv1_" := by
            obtain ⟨-, -, ⟨h, -⟩ | ⟨-, _, -, -, -, h, -⟩⟩ := slot_iff.mp hs
            · exact absurd h hr'.2
            · exact h
          simp only [hs, Option.toList_some, List.filter_cons, ha, beq_self_eq_true, ite_true, List.filter_nil,
            List.length_singleton] at hc
          simp only [Option.bind_some]
          cases host s with
          | none => simp only [Option.elim_none]; exact ⟨hn, fun _ => by omega⟩
          | some p =>
            have := Std.HashSet.size_insert_le (m := names) (k := p)
            simp only [Option.elim_some]; exact ⟨by omega, fun _ => by omega⟩
      · simp only [hr, Bool.false_eq_true, ite_false]
        exact ⟨hn, fun ha => by have := hc ha; omega⟩
    rw [nativeWalk]
    simp only [hv, h1, h2]
    generalize hg : (if (a && typeOf m != "reasoning") = true then
      ((nativeSlot a m).bind host).elim names names.insert else names) = names'
    obtain ⟨g1, g2⟩ := hnames names' hg
    simp only [Nat.not_lt.mpr g1, ite_false]
    cases hd : nativeFate a read m ((nativeSlot a m).bind host) with
    | refuse => exact absurd hd (fate_fine hm)
    | drop => exact walk_accepts t names' done g1 g2 ht
    | send x => exact walk_accepts t names' (x :: done) g1 g2 ht

theorem prepare_accepts {a : Bool} {r : Members} {host : Impl.Edge.Sealed → Option String}
    {read : String → Option Json} (h0 : ∀ v, get "store" (uniq r) = some v → v = .bool false)
    (h1 : isSet "previous_response_id" (uniq r) = false) (h2 : isSet "conversation" (uniq r) = false)
    (h3 : ¬ Private (object (without ["input"] (uniq r))))
    (hi : (∃ t, get "input" (uniq r) = some (.str t) ∧ ¬ Private (.str t)) ∨
      (∃ is, get "input" (uniq r) = some (.arr is) ∧ ∀ v ∈ is.toList, ∃ m, members v = some m ∧ Fine a host m) ∧
        (a = true → (approvals (nativeSlots a r)).length ≤ 256)) :
    ∃ out, nativePrepare a r ((nativeSlots a r).map host) read = some out := by
  have hs : (get "store" (uniq r)).any (· != .bool false) = false := by
    cases hg : get "store" (uniq r) with
    | none => rfl
    | some v => rw [h0 v hg]; rfl
  have hx : ∀ j, ¬ Private j → privateInput j = false := by
    intro j hj
    cases hc : privateInput j with
    | false => rfl
    | true => exact absurd ((privateInput_iff _).mp hc) hj
  simp only [nativePrepare, hs, h1, h2, hx _ h3, Bool.or_false, Bool.false_eq_true, ite_false]
  rcases hi with ⟨t, ht, hp⟩ | ⟨⟨is, hi, h⟩, hc⟩
  · have : privateText t = false := by
      cases hc : privateText t with
      | false => rfl
      | true => exact absurd ((privateText_iff t).mp hc) hp
    simp [ht, this]
  · have he : elems "input" (uniq r) = is.toList := by simp [elems, listOf, hi]
    rw [slots_eq, he] at hc ⊢
    obtain ⟨xs, hw⟩ := walk_accepts (read := read) is ∅ [] (by simp) (by simpa using hc) h
    simp only [hi, hw, Option.map_some]
    exact ⟨_, rfl⟩

/-! ## Continuation state -/

/-- The seal of a text, if there is one. -/
def sealOf (aad : String) (t : Option String) : List Impl.Edge.Sealed := t.toList.map (⟨.route, aad, ·⟩)

/-- The seals of an item: of its route, then of its block. -/
def itemSeals (v : Json) : Option (List Impl.Edge.Sealed) :=
  match members v with
  | none => some []
  | some m => (routeText m).bind fun r => (blockText m).map fun b => sealOf "route" r ++ sealOf "item" b

def allSeals : List Json → Option (List Impl.Edge.Sealed)
  | [] => some []
  | v :: t => (itemSeals v).bind fun a => (allSeals t).map (a ++ ·)

theorem routeScan_eq : ∀ (is : Json.Items) (ss : List Impl.Edge.Sealed),
    routeScan is ss = (allSeals is.toList).map (·.reverse ++ ss)
  | .nil, ss => by simp [routeScan, allSeals, Json.Items.toList]
  | .cons v t, ss => by
    rw [routeScan]
    cases hv : members v with
    | none => simp [routeScan_eq t, allSeals, itemSeals, Json.Items.toList, hv]
    | some m =>
      cases hr : routeText m with
      | none => simp [allSeals, itemSeals, Json.Items.toList, hv, hr]
      | some r =>
        cases hb : blockText m with
        | none => simp [allSeals, itemSeals, Json.Items.toList, hv, hr, hb]
        | some b =>
          simp only [routeScan_eq t, allSeals, itemSeals, Json.Items.toList, hv, hr, hb, Option.bind_some,
            Option.map_some, Option.map_map]
          congr 1
          funext l
          cases r <;> cases b <;> simp [found, sealOf]

theorem routeSlots_eq (r : Members) : routeSlots r = (allSeals (elems "messages" (uniq r))).bind fun a =>
    (allSeals (elems "input" (uniq r))).map (a ++ ·) := by
  simp only [routeSlots, routeScan_eq, elems]
  cases allSeals (listOf "messages" (uniq r)).toList with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Option.bind_some, routeScan_eq]
    cases allSeals (listOf "input" (uniq r)).toList <;> simp

/-- What the text `t`, sealed for `aad`, gave: `o`, and `opened` says so. -/
def Gave (opened : List (Impl.Edge.Sealed × Option String)) (aad : String) (t o : Option String) : Prop :=
  t = none ∧ o = none ∨ ∃ u p, t = some u ∧ o = some p ∧ ((⟨.route, aad, u⟩ : Impl.Edge.Sealed), some p) ∈ opened

/-- `x` is sent for the item `v`: its state as it opened. -/
def Reopened (opened : List (Impl.Edge.Sealed × Option String)) (v x : Json) : Prop :=
  members v = none ∧ x = v ∨ ∃ m rt bt r b, members v = some m ∧ routeText m = some rt ∧ blockText m = some bt ∧
    Gave opened "route" rt r ∧ Gave opened "item" bt b ∧ x = object (openItem r b m)

theorem take_some {t o : Option String} {os os' : List (Option String)} (h : take t os = some (o, os')) :
    t = none ∧ o = none ∧ os' = os ∨ ∃ u p, t = some u ∧ o = some p ∧ os = some p :: os' := by
  unfold take at h
  split at h
  · cases h; exact .inl ⟨rfl, rfl, rfl⟩
  · cases h; exact .inr ⟨_, _, rfl, rfl, rfl⟩
  · cases h

theorem route_walk : ∀ (is : Json.Items) (os os' : List (Option String)) (done r : List Json),
    routeWalk is os done = some (r, os') → ∃ (l : List Impl.Edge.Sealed) (ps : List String) (xs : List Json),
      allSeals is.toList = some l ∧ ps.length = l.length ∧ os = ps.map some ++ os' ∧ r = done.reverse ++ xs ∧
      ∀ opened, (∀ e ∈ l.zip (ps.map some), e ∈ opened) →
        Each (fun v o => ∃ x, o = some x ∧ Reopened opened v x) is.toList xs
  | .nil, os, os', done, r, h => by
    simp only [routeWalk, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], [], [], rfl, rfl, by simp [h.2], by simp [h.1], fun _ _ => .nil⟩
  | .cons v t, os, os', done, r, h => by
    rw [routeWalk] at h
    cases hv : members v with
    | none =>
      simp only [hv] at h
      obtain ⟨l, ps, xs, h1, h2, h3, h4, h5⟩ := route_walk t _ _ _ _ h
      refine ⟨l, ps, v :: xs, ?_, h2, h3, by simp [h4], fun o ho => .send ⟨v, rfl, .inl ⟨hv, rfl⟩⟩ (h5 o ho)⟩
      simp [allSeals, itemSeals, Json.Items.toList, hv, h1]
    | some m =>
      simp only [hv] at h
      cases hr : routeText m with
      | none => simp [hr] at h
      | some rt =>
        simp only [hr, Option.bind_some] at h
        cases ht : take rt os with
        | none => simp [ht] at h
        | some a =>
          obtain ⟨r1, os1⟩ := a
          simp only [ht] at h
          cases hb : blockText m with
          | none => simp [hb] at h
          | some bt =>
            simp only [hb, Option.bind_some] at h
            cases ht' : take bt os1 with
            | none => simp [ht'] at h
            | some a =>
              obtain ⟨b1, os2⟩ := a
              simp only [ht'] at h
              obtain ⟨l, ps, xs, h1, h2, h3, h4, h5⟩ := route_walk t _ _ _ _ h
              refine ⟨sealOf "route" rt ++ sealOf "item" bt ++ l, r1.toList ++ b1.toList ++ ps,
                object (openItem r1 b1 m) :: xs, ?_, ?_, ?_, by simp [h4], ?_⟩
              · simp [allSeals, itemSeals, Json.Items.toList, hv, hr, hb, h1]
              · rcases take_some ht with ⟨rfl, rfl, rfl⟩ | ⟨u, p, rfl, rfl, rfl⟩ <;>
                  rcases take_some ht' with ⟨rfl, rfl, rfl⟩ | ⟨u', p', rfl, rfl, rfl⟩ <;> simp [sealOf, h2]
              · rcases take_some ht with ⟨rfl, rfl, rfl⟩ | ⟨u, p, rfl, rfl, rfl⟩ <;>
                  rcases take_some ht' with ⟨rfl, rfl, rfl⟩ | ⟨u', p', rfl, rfl, rfl⟩ <;> simp [h3]
              · intro o ho
                refine .send ⟨_, rfl, .inr ⟨m, rt, bt, r1, b1, hv, hr, hb, ?_, ?_, rfl⟩⟩ (h5 o fun e he => ho e ?_)
                all_goals
                  rcases take_some ht with ⟨rfl, rfl, rfl⟩ | ⟨u, p, rfl, rfl, rfl⟩ <;>
                    rcases take_some ht' with ⟨rfl, rfl, rfl⟩ | ⟨u', p', rfl, rfl, rfl⟩ <;>
                    simp_all [sealOf, Gave]

theorem take_opened (t : Option String) : ∀ {ps : List String} {os : List (Option String)},
    t.toList.length ≤ ps.length → ∃ o, take t (ps.map some ++ os) = some (o, (ps.drop t.toList.length).map some ++ os) := by
  intro ps os h
  cases t with
  | none => exact ⟨none, by simp [take]⟩
  | some u =>
    cases ps with
    | nil => simp at h
    | cons p ps => exact ⟨some p, by simp [take]⟩

theorem route_accepts : ∀ (is : Json.Items) (l : List Impl.Edge.Sealed) (ps : List String)
    (os : List (Option String)) (done : List Json), allSeals is.toList = some l → ps.length = l.length →
    ∃ xs, routeWalk is (ps.map some ++ os) done = some (xs, os)
  | .nil, l, ps, os, done, h, hl => by
    simp only [Json.Items.toList, allSeals, Option.some.injEq] at h
    subst h
    cases ps with
    | nil => exact ⟨done.reverse, rfl⟩
    | cons _ _ => simp at hl
  | .cons v t, l, ps, os, done, h, hl => by
    simp only [Json.Items.toList, allSeals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, l', hl', rfl⟩ := h
    rw [routeWalk]
    cases hv : members v with
    | none =>
      simp only [itemSeals, hv, Option.some.injEq] at ha
      subst ha
      exact route_accepts t l' ps os _ hl' (by simpa using hl)
    | some m =>
      simp only [itemSeals, hv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
      obtain ⟨rt, hr, bt, hb, rfl⟩ := ha
      simp only [sealOf, List.length_append, List.length_map] at hl
      obtain ⟨o1, h1⟩ := take_opened rt (ps := ps) (os := os) (by omega)
      obtain ⟨o2, h2⟩ := take_opened bt (ps := ps.drop rt.toList.length) (os := os) (by simp; omega)
      simp only [hr, hb, Option.bind_some, h1, h2]
      exact route_accepts t l' _ os _ hl' (by simp; omega)

theorem routeText_none {m : Members} : routeText m = none ↔ ∃ b, (get "provant" m).bind members = some b ∧
    isSet "route" b = true ∧ ¬ "pv-route-v1:".toList <+: (getStr "route" b).toList := by
  unfold routeText
  cases h : (get "provant" m).bind members with
  | none => simp
  | some b => cases hg : isSet "route" b <;> simp [hg, cut_none, routePrefix]

theorem not_both {s : String} (h : "provant:{".toList <+: s.toList) :
    ¬ "provant:pv-route-v1:".toList <+: s.toList := by
  rintro ⟨l, hl⟩
  obtain ⟨l', hl'⟩ := h
  rw [← hl'] at hl
  simp at hl

theorem blockText_none {m : Members} : blockText m = none ↔ typeOf m = "reasoning" ∧
    "provant:{".toList <+: (getStr "encrypted_content" m).toList := by
  unfold blockText
  by_cases ht : typeOf m = "reasoning"
  · simp only [ht, ite_true, true_and]
    cases h : cut "provant:pv-route-v1:" (getStr "encrypted_content" m) with
    | some t =>
      simp only [reduceCtorEq, false_iff]
      exact fun hc => not_both hc (prefix_iff.mpr ⟨t, cut_iff.mp h⟩)
    | none =>
      by_cases hc : (getStr "encrypted_content" m).startsWith "provant:{" = true
      · simp only [hc, ite_true, true_iff]; exact String.startsWith_string_iff.mp hc
      · simp only [hc, Bool.false_eq_true, ite_false, reduceCtorEq, false_iff]
        exact fun h => hc (String.startsWith_string_iff.mpr h)
  · simp [ht]

theorem itemSeals_none {v : Json} : itemSeals v = none ↔ ∃ m, members v = some m ∧ Clear m := by
  unfold itemSeals Clear
  cases hv : members v with
  | none => simp
  | some m =>
    simp only [Option.some.injEq, exists_eq_left', ← routeText_none, ← blockText_none]
    cases routeText m <;> cases blockText m <;> simp

theorem allSeals_none : ∀ vs : List Json, allSeals vs = none ↔ ∃ v ∈ vs, ∃ m, members v = some m ∧ Clear m
  | [] => by simp [allSeals]
  | v :: t => by
    have ih := allSeals_none t
    simp only [← itemSeals_none] at ih
    simp only [allSeals, List.mem_cons, exists_eq_or_imp, ← itemSeals_none, ← ih]
    cases itemSeals v <;> cases allSeals t <;> simp

theorem itemSeals_mem {v : Json} {l : List Impl.Edge.Sealed} (h : itemSeals v = some l) :
    ∀ s ∈ l, s.key = .route ∧ ∃ m, members v = some m ∧
      ((∃ b, (get "provant" m).bind members = some b ∧ getStr "route" b = "pv-route-v1:" ++ s.text ∧
          s.aad = "route") ∨
        typeOf m = "reasoning" ∧ getStr "encrypted_content" m = "provant:pv-route-v1:" ++ s.text ∧
          s.aad = "item") := by
  unfold itemSeals at h
  cases hv : members v with
  | none => simp only [hv, Option.some.injEq] at h; subst h; simp
  | some m =>
    simp only [hv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨rt, hr, bt, hb, rfl⟩ := h
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · simp only [sealOf, List.mem_map, Option.mem_toList] at hs
      obtain ⟨t, rfl, rfl⟩ := hs
      refine ⟨rfl, m, rfl, .inl ?_⟩
      unfold routeText at hr
      split at hr
      · cases hr
      · rename_i b hb'
        split at hr
        · simp only [Option.map_eq_some_iff, Option.some.injEq, exists_eq_right] at hr
          exact ⟨b, hb', cut_iff.mp hr, rfl⟩
        · cases hr
    · simp only [sealOf, List.mem_map, Option.mem_toList] at hs
      obtain ⟨t, rfl, rfl⟩ := hs
      refine ⟨rfl, m, rfl, .inr ?_⟩
      unfold blockText at hb
      split at hb
      · rename_i ht
        split at hb
        · rename_i u hu
          cases hb
          exact ⟨ht, cut_iff.mp hu, rfl⟩
        · split at hb <;> cases hb
      · cases hb

theorem allSeals_mem : ∀ {vs : List Json} {l : List Impl.Edge.Sealed}, allSeals vs = some l → ∀ s ∈ l,
    s.key = .route ∧ ∃ v ∈ vs, ∃ m, members v = some m ∧
      ((∃ b, (get "provant" m).bind members = some b ∧ getStr "route" b = "pv-route-v1:" ++ s.text ∧
          s.aad = "route") ∨
        typeOf m = "reasoning" ∧ getStr "encrypted_content" m = "provant:pv-route-v1:" ++ s.text ∧
          s.aad = "item")
  | [], l, h, s, hs => by simp only [allSeals, Option.some.injEq] at h; subst h; simp at hs
  | v :: t, l, h, s, hs => by
    simp only [allSeals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, l', hl', rfl⟩ := h
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨h1, m, h2⟩ := itemSeals_mem ha s hs
      exact ⟨h1, v, List.mem_cons_self, m, h2⟩
    · obtain ⟨h1, w, hw, h2⟩ := allSeals_mem hl' s hs
      exact ⟨h1, w, List.mem_cons_of_mem _ hw, h2⟩

theorem gave_route {opened : List (Impl.Edge.Sealed × Option String)} {m : Members} {rt bt r b : Option String}
    (hd : Distinct m) (hr : routeText m = some rt) (hb : blockText m = some bt)
    (gr : Gave opened "route" rt r) (gb : Gave opened "item" bt b) : Continued opened m (openItem r b m) := by
  have hget : ∀ k, k ≠ "encrypted_content" → get k (openItem r b m) =
      get k (match (get "provant" m).bind members with
        | none => m
        | some ms => put "provant" (object (r.elim ms fun p => put "route" (.str p) ms)) m) := by
    intro k hk
    cases b with
    | none => rfl
    | some p => simp only [openItem, Option.elim_some, get_put, hk, ite_false]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Distinct (match (get "provant" m).bind members with
        | none => m
        | some ms => put "provant" (object (r.elim ms fun p => put "route" (.str p) ms)) m) := by
      split
      · exact hd
      · exact distinct_put hd
    cases b with
    | none => exact h1
    | some p => exact distinct_put h1
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [hget k hk.2]
    split
    · rfl
    · simp only [get_put, hk.1, ite_false]
  · intro ms hms
    rw [hget _ (by decide), hms]
    obtain ⟨j, -, hj⟩ := Option.bind_eq_some_iff.mp hms
    have hdm := members_distinct hj
    unfold routeText at hr
    simp only [hms] at hr
    refine ⟨r.elim ms fun p => put "route" (.str p) ms, by simp only [get_put, ite_true], ?_, ?_, ?_, ?_⟩
    · cases r with
      | none => exact hdm
      | some p => exact distinct_put hdm
    · intro k hk
      cases r with
      | none => rfl
      | some p => simp only [Option.elim_some, get_put, hk, ite_false]
    · intro hg
      simp only [hg, Bool.false_eq_true, ite_false, Option.some.injEq] at hr
      subst hr
      rcases gr with ⟨-, rfl, -⟩ | ⟨u, p, h, -⟩
      · rfl
      · cases h
    · intro hg
      simp only [hg, ite_true, Option.map_eq_some_iff] at hr
      obtain ⟨t, ht, rfl⟩ := hr
      rcases gr with ⟨h, -⟩ | ⟨u, p, h, rfl, hm⟩
      · cases h
      · cases h
        exact ⟨_, p, hm, rfl, rfl, cut_iff.mp ht, by simp [get_put]⟩
  · intro hms
    rw [hget _ (by decide), hms]
  · have h0 : blockText m ≠ none := by simp [hb]
    unfold blockText at hb
    by_cases ht : typeOf m = "reasoning"
    · simp only [ht, ite_true] at hb
      cases hc : cut "provant:pv-route-v1:" (getStr "encrypted_content" m) with
      | some t =>
        simp only [hc, Option.some.injEq] at hb
        subst hb
        rcases gb with ⟨h, -⟩ | ⟨u, p, h, rfl, hm⟩
        · cases h
        · cases h
          exact .inl ⟨_, p, hm, rfl, rfl, ht, cut_iff.mp hc, by simp [openItem, get_put]⟩
      | none =>
        simp only [hc] at hb
        split at hb
        · cases hb
        · rename_i hs
          simp only [Option.some.injEq] at hb
          subst hb
          rcases gb with ⟨-, rfl, -⟩ | ⟨u, p, h, -⟩
          · refine .inr ⟨?_, fun _ => ⟨cut_none.mp hc, fun h => hs (String.startsWith_string_iff.mpr h)⟩⟩
            simp only [openItem, Option.elim_none]
            split
            · rfl
            · simp [get_put]
          · cases h
    · simp only [ht, ite_false, Option.some.injEq] at hb
      subst hb
      rcases gb with ⟨-, rfl, -⟩ | ⟨u, p, h, -⟩
      · refine .inr ⟨?_, fun h => absurd h ht⟩
        simp only [openItem, Option.elim_none]
        split
        · rfl
        · simp [get_put]
      · cases h

theorem Each.imp {R S : Json → Option Json → Prop} (h : ∀ v o, R v o → S v o) {vs xs : List Json}
    (e : Each R vs xs) : Each S vs xs := by
  induction e with
  | nil => exact .nil
  | drop hr _ ih => exact .drop (h _ _ hr) ih
  | send hr _ ih => exact .send (h _ _ hr) ih

theorem reopened {opened : List (Impl.Edge.Sealed × Option String)} (v : Json) (o : Option Json)
    (h : ∃ x, o = some x ∧ Reopened opened v x) : Continues opened v o := by
  obtain ⟨x, rfl, ⟨hv, rfl⟩ | ⟨m, rt, bt, r, b, hv, hr, hb, gr, gb, rfl⟩⟩ := h
  · exact .other hv
  · exact .item hv (gave_route (members_distinct hv) hr hb gr gb)

/-- One array of the request. -/
theorem routeIn_spec {k : String} {q q' : Members} {os os' : List (Option String)}
    (h : routeIn k q os = some (q', os')) : ∃ (l : List Impl.Edge.Sealed) (ps : List String),
      allSeals (elems k q) = some l ∧ ps.length = l.length ∧ os = ps.map some ++ os' ∧
      (∀ j, j ≠ k → get j q' = get j q) ∧ (Distinct q → Distinct q') ∧
      ∀ opened, (∀ e ∈ l.zip (ps.map some), e ∈ opened) → Each (Continues opened) (elems k q) (elems k q') := by
  unfold routeIn at h
  split at h
  · rename_i is hi
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨xs, os1⟩, hw, rfl, rfl⟩ := h
    obtain ⟨l, ps, ys, h1, h2, h3, h4, h5⟩ := route_walk is os _ [] _ hw
    have e1 : elems k q = is.toList := by simp [elems, listOf, hi]
    have e2 : elems k (put k (array xs) q) = xs := elems_array (by simp [get_put])
    refine ⟨l, ps, e1 ▸ h1, h2, h3, fun j hj => by simp [get_put, hj], distinct_put, fun o ho => ?_⟩
    simp only [List.reverse_nil, List.nil_append] at h4
    rw [e1, e2, h4]
    exact (h5 o ho).imp reopened
  · rename_i hn
    cases h
    have e : elems k q = [] := by
      unfold elems listOf
      split
      · rename_i is hi; exact absurd hi (hn is)
      · rfl
    exact ⟨[], [], by simp [e, allSeals], rfl, rfl, fun _ _ => rfl, id, fun _ _ => by rw [e]; exact .nil⟩

theorem elems_congr {k : String} {xs ys : Members} (h : get k xs = get k ys) : elems k xs = elems k ys := by
  unfold elems listOf; rw [h]

theorem open_spec {r out : Members} {os : List (Option String)} (h : routeOpen r os = some out) :
    ∃ (ss : List Impl.Edge.Sealed) (ps : List String), routeSlots r = some ss ∧ ps.length = ss.length ∧
      ps.map some <+: os ∧ Distinct out ∧
      (∀ k, k ∉ ["messages", "input"] → get k out = get k (uniq r)) ∧
      ∀ k ∈ ["messages", "input"], Each (Continues (ss.zip os)) (elems k (uniq r)) (elems k out) := by
  simp only [routeOpen, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  obtain ⟨⟨out', os2⟩, ⟨⟨q, os1⟩, h1, h2⟩, rfl⟩ := h
  replace h2 : routeIn "input" q os1 = some (out', os2) := h2
  obtain ⟨l1, ps1, a1, a2, a3, a4, a5, a6⟩ := routeIn_spec h1
  obtain ⟨l2, ps2, b1, b2, b3, b4, b5, b6⟩ := routeIn_spec h2
  have ei : elems "input" q = elems "input" (uniq r) := elems_congr (a4 _ (by decide))
  have em : elems "messages" out' = elems "messages" q := elems_congr (b4 _ (by decide))
  have hz : (l1 ++ l2).zip os = l1.zip (ps1.map some) ++ l2.zip (ps2.map some) := by
    rw [a3, b3, List.zip_append (by simp [a2])]
    congr 1
    have := List.zip_append (l₁ := l2) (r₁ := []) (l₂ := ps2.map some) (r₂ := os2) (by simp [b2])
    simpa using this
  refine ⟨l1 ++ l2, ps1 ++ ps2, by simp [routeSlots_eq, a1, ← ei, b1], by simp [a2, b2],
    ⟨os2, by simp [a3, b3]⟩, b5 (a5 (uniq_distinct r)), ?_, ?_⟩
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [b4 k hk.2, a4 k hk.1]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rw [hz]
    rcases hk with rfl | rfl
    · rw [em]; exact a6 _ fun e he => List.mem_append_left _ he
    · rw [← ei]; exact b6 _ fun e he => List.mem_append_right _ he

theorem routeIn_accepts {k : String} {q : Members} {l : List Impl.Edge.Sealed} {ps : List String}
    {os : List (Option String)} (h : allSeals (elems k q) = some l) (hl : ps.length = l.length) :
    ∃ q', routeIn k q (ps.map some ++ os) = some (q', os) := by
  unfold routeIn
  split
  · rename_i is hi
    have e : elems k q = is.toList := by simp [elems, listOf, hi]
    obtain ⟨xs, hx⟩ := route_accepts is l ps os [] (e ▸ h) hl
    exact ⟨_, by rw [hx]; rfl⟩
  · rename_i hn
    have e : elems k q = [] := by
      unfold elems listOf
      split
      · rename_i is hi; exact absurd hi (hn is)
      · rfl
    simp only [e, allSeals, Option.some.injEq] at h
    subst h
    cases ps with
    | nil => exact ⟨q, rfl⟩
    | cons _ _ => simp at hl

theorem open_accepts (r : Members) (os : List (Option String)) : (routeOpen r os).isSome = true ↔
    ∃ (ss : List Impl.Edge.Sealed) (ps : List String), routeSlots r = some ss ∧ ps.length = ss.length ∧
      ps.map some <+: os := by
  constructor
  · intro h
    obtain ⟨out, h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨ss, ps, h1, h2, h3, -⟩ := open_spec h
    exact ⟨ss, ps, h1, h2, h3⟩
  · rintro ⟨ss, ps, h1, h2, os', rfl⟩
    simp only [routeSlots_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
    obtain ⟨l1, a1, l2, b1, rfl⟩ := h1
    simp only [List.length_append] at h2
    have hsplit : ps.map some ++ os' = (ps.take l1.length).map some ++ ((ps.drop l1.length).map some ++ os') := by
      rw [← List.append_assoc, ← List.map_append, List.take_append_drop]
    obtain ⟨q, hq⟩ := routeIn_accepts (os := (ps.drop l1.length).map some ++ os') a1
      (ps := ps.take l1.length) (by simp; omega)
    obtain ⟨-, -, -, -, -, a4, -⟩ := routeIn_spec hq
    have ei : elems "input" q = elems "input" (uniq r) := elems_congr (a4 _ (by decide))
    obtain ⟨q', hq'⟩ := routeIn_accepts (os := os') (ei ▸ b1) (ps := ps.drop l1.length) (by simp; omega)
    rw [routeOpen, hsplit, hq]
    simp only [Option.bind_some, hq', Option.map_some, Option.isSome_some]

/-! ## Names -/

theorem reserved_iff (r : Members) : reservedField r = true ↔ ∃ m ∈ r, m.1 ≠ "model" ∧
    m.1.map lower ∈ ["model", "provider", "user", "safety_identifier", "account", "payer", "pricing_version",
      "price_books", "settlement", "attributes", "gateway_secret", "deployment", "base_url", "api_key",
      "authorization"] := by
  simp only [reservedField, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem, reserved]

theorem single_iff (r : Members) : singleCandidate r = true ↔ ∀ m ∈ r,
    m.1.map lower ∈ ["n", "best_of", "candidate_count"] → m.2 = .num 1 0 := by
  simp only [singleCandidate, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, candidates]
  refine forall_congr' fun m => forall_congr' fun _ => ?_
  rw [← Bool.not_eq_true, List.contains_iff_mem, Classical.or_iff_not_imp_left, Classical.not_not]

theorem identity_iff (user account : String) (attributes : List (String × String)) (authorized : Bool)
    (s : Source) (v : String) : identityOf user account attributes authorized s = some v ↔
      authorized = true ∧ v ≠ "" ∧ (match s with
        | .user => user = v
        | .account => account = v
        | .attribute name => attributes.lookup name = some v) := by
  unfold identityOf
  cases authorized
  · simp
  · cases s with
    | user => by_cases h : user = "" <;> simp [h]; intro e h'; simp_all
    | account => by_cases h : account = "" <;> simp [h]; intro e h'; simp_all
    | «attribute» name =>
      cases h : attributes.lookup name with
      | none => simp [h]
      | some w => by_cases hw : w = "" <;> simp [h, hw]; intro e h'; simp_all

/-! ## The operator's edits -/

theorem fold_option : ∀ k ∈ options, k.map fold = k := by
  intro k hk
  rw [← String.toList_inj, String.toList_map]
  simp only [options, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem fold_group : ∀ k ∈ ["reasoning", "text", "effort", "verbosity"], k.map fold = k := by
  intro k hk
  rw [← String.toList_inj, String.toList_map]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> decide

theorem spelled {k : String} (h : k.map fold = k) (ms : Members) :
    (unspelled k ms).filter (fun m => m.1.map fold == k) = [] := by
  simp only [unspelled, h, List.filter_filter, List.filter_eq_nil_iff, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq, not_and, Classical.not_not]
  exact fun m _ e => e

/-- A change of `k` leaves the members of other names, whatever their spelling, as they are. -/
theorem change_other {who : Source → Option String} {k : String} {ms ms' : Members} {c : Change}
    (h : change who k ms c = some ms') {p : String × Json → Bool}
    (hp : ∀ m, p m = true → m.1.map fold ≠ k.map fold) : ms'.filter p = ms.filter p := by
  have hu : (unspelled k ms).filter p = ms.filter p := by
    simp only [unspelled, List.filter_filter]
    refine List.filter_congr fun m _ => ?_
    cases hm : p m with
    | false => simp
    | true => simpa using hp m hm
  have hc : ∀ v, ((k, v) :: unspelled k ms).filter p = ms.filter p := by
    intro v
    have : p (k, v) = false := by
      cases hm : p (k, v) with
      | false => rfl
      | true => exact absurd rfl (hp _ hm)
    simp [this, hu]
  cases c with
  | remove => simp only [change, Option.some.injEq] at h; exact h ▸ hu
  | add v =>
    simp only [change, Option.some.injEq] at h
    split at h
    · exact h ▸ rfl
    · exact h ▸ hc v
  | set v => simp only [change, Option.some.injEq] at h; exact h ▸ hc v
  | identity s other =>
    simp only [change, Option.map_eq_some_iff] at h
    obtain ⟨v, -, rfl⟩ := h
    exact hc _

theorem get_of_filter {k : String} {p : String × Json → Bool} {xs ys : Members} (hp : ∀ v, p (k, v) = true)
    (h : xs.filter p = ys.filter p) : get k xs = get k ys := by
  rw [← get_filter hp xs, h, get_filter hp ys]

theorem change_get {who : Source → Option String} {k j : String} {ms ms' : Members} {c : Change}
    (h : change who k ms c = some ms') (hj : j.map fold ≠ k.map fold) : get j ms' = get j ms :=
  get_of_filter (p := fun m => m.1.map fold != k.map fold) (by simp [hj]) (change_other h (by simp))

/-- What a change makes of its own member. -/
theorem change_self {who : Source → Option String} {k : String} (hk : k.map fold = k) {ms ms' : Members}
    {c : Change} (h : change who k ms c = some ms') :
    Decided who k (ms.filter fun m => m.1.map fold == k) (ms'.filter fun m => m.1.map fold == k) c := by
  have hc : ∀ v, ((k, v) :: unspelled k ms).filter (fun m => m.1.map fold == k) = [(k, v)] := by
    intro v; simp [hk, spelled hk ms]
  cases c with
  | remove => simp only [change, Option.some.injEq] at h; exact h ▸ spelled hk ms
  | add v =>
    simp only [change, Option.some.injEq] at h
    have hg : get k (ms.filter fun m => m.1.map fold == k) = get k ms := get_filter (by simp [hk]) ms
    simp only [Decided, hg]
    split at h
    · rename_i hs; subst h; simp only [hs, ite_true]
    · rename_i hs; subst h; simp only [hs, Bool.false_eq_true, ite_false]; exact hc v
  | set v => simp only [change, Option.some.injEq] at h; exact h ▸ hc v
  | identity s other =>
    simp only [change, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨v, hv, hc _⟩

theorem change_distinct {who : Source → Option String} {k : String} {ms ms' : Members}
    {c : Change} (h : change who k ms c = some ms') (hd : Distinct ms) : Distinct ms' := by
  have hu : Distinct (unspelled k ms) := distinct_filter hd
  have hc : ∀ v, Distinct ((k, v) :: unspelled k ms) := by
    intro v
    simp only [Distinct, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, hu⟩
    obtain ⟨m, hm, e⟩ := List.mem_map.mp hm
    simp only [unspelled, List.mem_filter, bne_iff_ne] at hm
    exact hm.2 (by rw [e])
  cases c with
  | remove => simp only [change, Option.some.injEq] at h; exact h ▸ hu
  | add v =>
    simp only [change, Option.some.injEq] at h
    split at h
    · exact h ▸ hd
    · exact h ▸ hc v
  | set v => simp only [change, Option.some.injEq] at h; exact h ▸ hc v
  | identity s other =>
    simp only [change, Option.map_eq_some_iff] at h
    obtain ⟨v, -, rfl⟩ := h
    exact hc _

/-- Where the options stand. -/
theorem place_top {r : Bool} {key k : String} (h : place r key = .top k) (ho : key ∈ options) :
    k = key ∧ key ∈ writable r := by
  unfold place at h
  simp only [options, List.mem_cons, List.not_mem_nil, or_false] at ho
  cases r
  · simp only [Bool.not_false, ite_true, Place.top.injEq] at h
    exact ⟨h.symm, by simpa [writable] using ho⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    split at h <;> simp only [reduceCtorEq, Place.top.injEq] at h
    subst h
    refine ⟨rfl, ?_⟩
    simp only [writable, List.mem_cons, List.not_mem_nil, or_false]
    grind

theorem place_under {r : Bool} {key g k : String} (h : place r key = .under g k) :
    r = true ∧ (key = "reasoning_effort" ∧ g = "reasoning" ∧ k = "effort" ∨
      key = "verbosity" ∧ g = "text" ∧ k = "verbosity") := by
  unfold place at h
  cases r
  · simp at h
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    split at h <;> simp_all

theorem group_put (g : String) {ms : Members} (body : Members) (h : Distinct ms) :
    group g (put g (object ms) body) = ms := by
  simp [group, get_put, members_object h]

theorem group_congr {g : String} {xs ys : Members} (h : get g xs = get g ys) : group g xs = group g ys := by
  unfold group; rw [h]

theorem group_distinct (g : String) (body : Members) : Distinct (group g body) := by
  unfold group
  cases h : (get g body).bind members with
  | none => exact List.nodup_nil
  | some ms =>
    obtain ⟨j, -, hj⟩ := Option.bind_eq_some_iff.mp h
    exact members_distinct hj

theorem group_not_set {g : String} {body : Members} (h : isSet g body = false) : group g body = [] := by
  unfold isSet at h
  unfold group
  split at h
  · rename_i h'; simp [h']
  · rename_i h'; simp [h', members]
  · cases h

/-- An edit of an option that stands in the object `g`. -/
theorem edit_under {r : Bool} {who : Source → Option String} {body out : Members} {e : Edit} {g k : String}
    (hp : place r e.key = .under g k) (h : edit r who body e = some out) :
    e.change = .remove ∧ group g body = [] ∧ out = body ∨
      ∃ ms', change who k (group g body) e.change = some ms' ∧ out = put g (object ms') body := by
  unfold edit at h
  split at h
  · cases h
  · simp only [hp] at h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨ms, ⟨j, hj, hm⟩, ms', hc, rfl⟩ := h
      have hg : group g body = ms := by simp [group, hj, hm]
      exact .inr ⟨ms', hg ▸ hc, rfl⟩
    · rename_i hn
      have hg := group_not_set (by simpa using hn)
      split at h
      · rename_i hr
        cases h
        exact .inl ⟨hr, hg, rfl⟩
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨ms', hc, rfl⟩ := h
        exact .inr ⟨ms', by rw [hg]; exact hc, rfl⟩

theorem edit_option {r : Bool} {who : Source → Option String} {body out : Members} {e : Edit}
    (h : edit r who body e = some out) : e.key ∈ options := by
  unfold edit at h
  split at h
  · cases h
  · rename_i hc; simpa using hc

theorem edit_top {r : Bool} {who : Source → Option String} {body out : Members} {e : Edit} {k : String}
    (hp : place r e.key = .top k) (h : edit r who body e = some out) :
    change who k body e.change = some out := by
  have ho := edit_option h
  simp only [edit, List.contains_iff_mem.mpr ho, Bool.not_true, Bool.false_eq_true, ite_false, hp] at h
  exact h

theorem edit_nowhere {r : Bool} {who : Source → Option String} {body out : Members} {e : Edit}
    (hp : place r e.key = .nowhere) (h : edit r who body e = some out) : out = body := by
  have ho := edit_option h
  simp only [edit, List.contains_iff_mem.mpr ho, Bool.not_true, Bool.false_eq_true, ite_false, hp,
    Option.some.injEq] at h
  exact h.symm

theorem edit_keeps {r : Bool} {who : Source → Option String} {body out : Members} {e : Edit}
    (h : edit r who body e = some out) {k : String} (hk : k.map fold ∉ writable r) :
    get k out = get k body := by
  have ho := edit_option h
  cases hp : place r e.key with
  | nowhere => rw [edit_nowhere hp h]
  | top j =>
    obtain ⟨rfl, hw⟩ := place_top hp ho
    refine change_get (edit_top hp h) fun he => hk ?_
    rw [he, fold_option _ ho]; exact hw
  | under g j =>
    obtain ⟨rfl, hg⟩ := place_under hp
    rcases edit_under hp h with ⟨-, -, rfl⟩ | ⟨ms', -, rfl⟩
    · rfl
    · have : k ≠ g := by
        rintro rfl
        rcases hg with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
        · exact hk (by rw [fold_group _ (by simp)]; simp [writable])
        · exact hk (by rw [fold_group _ (by simp)]; simp [writable])
      simp [get_put, this]

theorem edit_group {r : Bool} {who : Source → Option String} {body out : Members} {e : Edit}
    (h : edit r who body e = some out) {g n k : String} (hg : (g, n) ∈ [("reasoning", "effort"), ("text", "verbosity")])
    (hk : k.map fold ≠ n) : get k (group g out) = get k (group g body) := by
  have ho := edit_option h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg
  have hf : g.map fold = g := by rcases hg with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact fold_group _ (by simp)
  cases hp : place r e.key with
  | nowhere => rw [edit_nowhere hp h]
  | top j =>
    obtain ⟨rfl, hw⟩ := place_top hp ho
    rw [group_congr (change_get (edit_top hp h) ?_)]
    rw [hf, fold_option _ ho]
    rintro rfl
    rcases hg with ⟨hg, -⟩ | ⟨hg, -⟩ <;> rw [hg] at ho <;> exact absurd ho (by decide)
  | under g' j =>
    obtain ⟨-, hg'⟩ := place_under hp
    rcases edit_under hp h with ⟨-, -, rfl⟩ | ⟨ms', hc, rfl⟩
    · rfl
    · by_cases he : g = g'
      · subst he
        rw [group_put _ _ (change_distinct hc (group_distinct _ _))]
        refine change_get hc fun hj => hk ?_
        rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hg' with ⟨-, h1, rfl⟩ | ⟨-, h1, rfl⟩
        · rw [hj, fold_group _ (by simp)]
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · rw [hj, fold_group _ (by simp)]
      · rw [group_congr (xs := put g' (object ms') body) (ys := body) (by simp [get_put, he])]

/-- An edit of another option leaves the option `key` as it is. -/
theorem edit_other {r : Bool} {who : Source → Option String} {body out : Members} {e : Edit}
    (h : edit r who body e = some out) {key : String} (hk : key ∈ options) (hne : key ≠ e.key) :
    spellings r key out = spellings r key body := by
  have ho := edit_option h
  cases hp : place r e.key with
  | nowhere => rw [edit_nowhere hp h]
  | top j =>
    obtain ⟨rfl, hw⟩ := place_top hp ho
    have hc := edit_top hp h
    unfold spellings
    cases hq : place r key with
    | nowhere => rfl
    | top k =>
      obtain ⟨rfl, -⟩ := place_top hq hk
      refine change_other hc fun m hm he => hne ?_
      simp only [beq_iff_eq] at hm
      rw [← hm, he, fold_option _ ho]
    | under g k =>
      obtain ⟨-, hg⟩ := place_under hq
      have : group g out = group g body := by
        refine group_congr (change_get hc ?_)
        rw [fold_option _ ho]
        rcases hg with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rw [fold_group _ (by simp)] <;> intro he <;>
          rw [← he] at ho <;> exact absurd ho (by decide)
      simp only [this]
  | under g j =>
    obtain ⟨-, hg⟩ := place_under hp
    rcases edit_under hp h with ⟨-, -, rfl⟩ | ⟨ms', -, rfl⟩
    · rfl
    · unfold spellings
      cases hq : place r key with
      | nowhere => rfl
      | top k =>
        obtain ⟨rfl, -⟩ := place_top hq hk
        have hgk : g ≠ k := by
          rintro rfl
          rcases hg with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> exact absurd hk (by decide)
        have hgf : g.map fold = g := by
          rcases hg with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> exact fold_group _ (by simp)
        simp only [put, List.filter_cons, hgf, beq_iff_eq, hgk, ite_false, without, List.filter_filter]
        refine List.filter_congr fun m _ => ?_
        by_cases hm : m.1.map fold = k
        · have : m.1 ≠ g := fun he => hgk (by rw [← hm, he, hgf])
          simp [hm, this]
        · simp [hm]
      | under g' k =>
        obtain ⟨-, hg'⟩ := place_under hq
        have : g' ≠ g := by
          rintro rfl
          rcases hg with ⟨h1, rfl, -⟩ | ⟨h1, rfl, -⟩ <;> rcases hg' with ⟨h2, h3, -⟩ | ⟨h2, h3, -⟩
          · exact hne (h2.trans h1.symm)
          · exact absurd h3 (by decide)
          · exact absurd h3 (by decide)
          · exact hne (h2.trans h1.symm)
        simp only [group_congr (g := g') (xs := put g (object ms') body) (ys := body) (by simp [get_put, this])]

theorem edit_self {r : Bool} {who : Source → Option String} {body out : Members} {e : Edit}
    (h : edit r who body e = some out) : Settled r who e body out := by
  have ho := edit_option h
  unfold Settled spellings
  cases hp : place r e.key with
  | nowhere => trivial
  | top k =>
    obtain ⟨rfl, -⟩ := place_top hp ho
    exact change_self (fold_option _ ho) (edit_top hp h)
  | under g k =>
    obtain ⟨-, hg⟩ := place_under hp
    have hk : k.map fold = k := by
      rcases hg with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact fold_group _ (by simp)
    rcases edit_under hp h with ⟨hr, hn, rfl⟩ | ⟨ms', hc, rfl⟩
    · simp [hr, hn, Decided]
    · simp only [group_put _ _ (change_distinct hc (group_distinct _ _))]
      exact change_self hk hc

theorem edit_distinct {r : Bool} {who : Source → Option String} {body out : Members} {e : Edit}
    (h : edit r who body e = some out) (hd : Distinct body) : Distinct out := by
  cases hp : place r e.key with
  | nowhere => exact edit_nowhere hp h ▸ hd
  | top k => exact change_distinct (edit_top hp h) hd
  | under g k =>
    rcases edit_under hp h with ⟨-, -, rfl⟩ | ⟨ms', -, rfl⟩
    · exact hd
    · exact distinct_put hd

theorem change_identity {who : Source → Option String} {k : String} {ms ms' : Members} {s : Source}
    {o : Option Source} (h : change who k ms (.identity s o) = some ms') :
    ∃ v, (who s).or (o.bind who) = some v := by
  simp only [change, Option.map_eq_some_iff] at h
  obtain ⟨v, hv, -⟩ := h
  exact ⟨v, hv⟩

theorem place_nowhere {r : Bool} {key : String} (h : place r key = .nowhere) :
    r = true ∧ key ∈ ["frequency_penalty", "presence_penalty", "seed"] := by
  unfold place at h
  cases r
  · simp at h
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    split at h <;> simp_all

theorem edit_identity {r : Bool} {who : Source → Option String} {body out : Members} {e : Edit}
    (h : edit r who body e = some out) {s : Source} {o : Option Source} (hc : e.change = .identity s o)
    (hn : ¬ (r = true ∧ e.key ∈ ["frequency_penalty", "presence_penalty", "seed"])) :
    ∃ v, (who s).or (o.bind who) = some v := by
  cases hp : place r e.key with
  | nowhere => exact absurd (place_nowhere hp) hn
  | top k => exact change_identity (hc ▸ edit_top hp h)
  | under g k =>
    rcases edit_under hp h with ⟨hr, -, -⟩ | ⟨ms', hc', -⟩
    · rw [hc] at hr; cases hr
    · exact change_identity (hc ▸ hc')

/-- The objects some options stand in are objects, if they are there. -/
def Grouped (r : Bool) (body : Members) : Prop :=
  r = true → ∀ g ∈ ["reasoning", "text"], isSet g body = true → ∃ ms, get g body = some (.obj ms)

theorem edit_accepts {r : Bool} {who : Source → Option String} {body : Members} {e : Edit}
    (ho : e.key ∈ options) (hi : ∀ s o, e.change = .identity s o → ∃ v, (who s).or (o.bind who) = some v)
    (hg : Grouped r body) : ∃ out, edit r who body e = some out := by
  have hc : ∀ k ms, ∃ ms', change who k ms e.change = some ms' := by
    intro k ms
    cases h : e.change with
    | remove => exact ⟨_, rfl⟩
    | add v => exact ⟨_, rfl⟩
    | set v => exact ⟨_, rfl⟩
    | identity s o => obtain ⟨v, hv⟩ := hi s o h; exact ⟨_, by simp only [change, hv]; rfl⟩
  simp only [edit, List.contains_iff_mem.mpr ho, Bool.not_true, Bool.false_eq_true, ite_false]
  cases hp : place r e.key with
  | nowhere => exact ⟨_, rfl⟩
  | top k => exact hc k body
  | under g k =>
    obtain ⟨hr, hk⟩ := place_under hp
    by_cases hv : isSet g body = true
    · obtain ⟨ms, hm⟩ := hg hr g (by rcases hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp) hv
      obtain ⟨ms', hc'⟩ := hc k (uniq ms.toList)
      exact ⟨put g (object ms') body, by simp [hv, hm, members, hc']⟩
    · by_cases hrm : e.change = .remove
      · exact ⟨body, by simp [hv, hrm]⟩
      · obtain ⟨ms', hc'⟩ := hc k []
        exact ⟨put g (object ms') body, by simp [hv, hrm, hc']⟩

theorem edit_grouped {r : Bool} {who : Source → Option String} {body out : Members} {e : Edit}
    (h : edit r who body e = some out) (hg : Grouped r body) : Grouped r out := by
  intro hr g hm hv
  have ho := edit_option h
  have hf : g.map fold = g := fold_group g (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; grind)
  have same : get g out = get g body → ∃ ms, get g out = some (.obj ms) := by
    intro he
    rw [he]; exact hg hr g hm (by rw [← hv]; exact (isSet_congr he).symm)
  cases hp : place r e.key with
  | nowhere => exact same (by rw [edit_nowhere hp h])
  | top j =>
    obtain ⟨rfl, hw⟩ := place_top hp ho
    refine same (change_get (edit_top hp h) ?_)
    rw [hf, fold_option _ ho]
    rintro rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm <;> rw [hm] at ho <;> exact absurd ho (by decide)
  | under g' j =>
    rcases edit_under hp h with ⟨-, -, rfl⟩ | ⟨ms', -, rfl⟩
    · exact same rfl
    · by_cases he : g = g'
      · subst he; exact ⟨.ofList ms', by simp only [get_put, ite_true, object_eq]⟩
      · exact same (by simp [get_put, he])

/-! ### All the edits -/

theorem edits_cons {r : Bool} {who : Source → Option String} {e : Edit} {es : List Edit} {body out : Members} :
    applyEdits r who (e :: es) body = some out ↔
      ∃ mid, edit r who body e = some mid ∧ applyEdits r who es mid = some out := by
  simp [applyEdits, List.foldlM_cons, Option.bind_eq_some_iff]

theorem edits_append {r : Bool} {who : Source → Option String} {xs ys : List Edit} {body out : Members} :
    applyEdits r who (xs ++ ys) body = some out ↔
      ∃ mid, applyEdits r who xs body = some mid ∧ applyEdits r who ys mid = some out := by
  simp [applyEdits, List.foldlM_append, Option.bind_eq_some_iff]

/-- What every edit keeps, all of them do. -/
theorem edits_ind {r : Bool} {who : Source → Option String} {P : Members → Members → Prop} {es : List Edit}
    (hr : ∀ b, P b b) (ht : ∀ a b c, P a b → P b c → P a c)
    (h1 : ∀ e ∈ es, ∀ b b', edit r who b e = some b' → P b b') {body out : Members}
    (h : applyEdits r who es body = some out) : P body out := by
  induction es generalizing body with
  | nil => simp only [applyEdits, List.foldlM_nil, Option.pure_def, Option.some.injEq] at h; exact h ▸ hr _
  | cons e es ih =>
    obtain ⟨mid, h2, h3⟩ := edits_cons.mp h
    exact ht _ _ _ (h1 e List.mem_cons_self _ _ h2) (ih (fun e he => h1 e (List.mem_cons_of_mem _ he)) h3)

theorem edits_keep {r : Bool} {who : Source → Option String} {es : List Edit} {body out : Members}
    (h : applyEdits r who es body = some out) {k : String} (hk : k.map fold ∉ writable r) :
    get k out = get k body :=
  edits_ind (P := fun b b' => get k b' = get k b) (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1)
    (fun _ _ _ _ h => edit_keeps h hk) h

theorem edits_group {r : Bool} {who : Source → Option String} {es : List Edit} {body out : Members}
    (h : applyEdits r who es body = some out) {g n k : String}
    (hg : (g, n) ∈ [("reasoning", "effort"), ("text", "verbosity")]) (hk : k.map fold ≠ n) :
    get k (group g out) = get k (group g body) :=
  edits_ind (P := fun b b' => get k (group g b') = get k (group g b)) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h2.trans h1) (fun _ _ _ _ h => edit_group h hg hk) h

theorem edits_distinct {r : Bool} {who : Source → Option String} {es : List Edit} {body out : Members}
    (h : applyEdits r who es body = some out) : Distinct body → Distinct out :=
  edits_ind (P := fun b b' => Distinct b → Distinct b') (fun _ => id) (fun _ _ _ h1 h2 h => h2 (h1 h))
    (fun _ _ _ _ h => edit_distinct h) h

theorem edits_untouched {r : Bool} {who : Source → Option String} {es : List Edit} {body out : Members}
    (h : applyEdits r who es body = some out) {key : String} (hk : key ∈ options) (hn : ∀ e ∈ es, e.key ≠ key) :
    spellings r key out = spellings r key body :=
  edits_ind (P := fun b b' => spellings r key b' = spellings r key b) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h2.trans h1) (fun e he _ _ h => edit_other h hk (hn e he).symm) h

theorem edits_last {r : Bool} {who : Source → Option String} {pre post : List Edit} {e : Edit}
    {body out : Members} (h : applyEdits r who (pre ++ e :: post) body = some out)
    (hp : ∀ x ∈ post, x.key ≠ e.key) :
    ∃ was, applyEdits r who pre body = some was ∧ Settled r who e was out := by
  obtain ⟨was, h1, h2⟩ := edits_append.mp h
  obtain ⟨mid, h3, h4⟩ := edits_cons.mp h2
  refine ⟨was, h1, ?_⟩
  have hs := edit_self h3
  unfold Settled at hs ⊢
  rwa [edits_untouched h4 (edit_option h3) hp]

theorem edits_each {r : Bool} {who : Source → Option String} {es : List Edit} {body out : Members}
    (h : applyEdits r who es body = some out) : ∀ e ∈ es, ∃ b b', edit r who b e = some b' := by
  intro e he
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem he
  obtain ⟨b, -, h2⟩ := edits_append.mp h
  obtain ⟨b', h3, -⟩ := edits_cons.mp h2
  exact ⟨b, b', h3⟩

theorem edits_accept {r : Bool} {who : Source → Option String} {es : List Edit}
    (h : ∀ e ∈ es, e.key ∈ options ∧ ∀ s o, e.change = .identity s o → ∃ v, (who s).or (o.bind who) = some v)
    {body : Members} (hg : Grouped r body) : ∃ out, applyEdits r who es body = some out := by
  induction es generalizing body with
  | nil => exact ⟨body, rfl⟩
  | cons e es ih =>
    obtain ⟨h1, h2⟩ := h e List.mem_cons_self
    obtain ⟨mid, h3⟩ := edit_accepts h1 h2 hg
    obtain ⟨out, h4⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he)) (edit_grouped h3 hg)
    exact ⟨out, edits_cons.mpr ⟨mid, h3, h4⟩⟩

/-! ## The client's own body -/

theorem pass_get (model k : String) (raw : Members) : get k (passBody model raw) =
    if k = "model" then some (.str model) else if k = "provider" then none
    else if k = "stream" ∧ get k (uniq raw) ≠ some (.bool true) then none else get k (uniq raw) := by
  simp only [passBody, get_put, get_without, List.mem_singleton]
  by_cases h1 : k = "model"
  · simp [h1]
  by_cases h2 : k = "provider"
  · simp [h2]
  simp only [h1, h2, ite_false]
  by_cases h3 : k = "stream"
  · subst h3
    simp only [true_and]
    split
    · rename_i hn
      rw [get_none]
      rintro ⟨a, v⟩ hm rfl
      simp only [List.mem_filter, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hm
      obtain ⟨hm, rfl⟩ := hm
      exact hn (mem_get (uniq_distinct raw) hm)
    · rename_i hy
      have hy := Classical.not_not.mp hy
      rw [hy]
      exact mem_get (distinct_filter (uniq_distinct raw)) (List.mem_filter.mpr ⟨get_mem hy, by simp⟩)
  · simp only [h3, false_and, ite_false]
    exact get_filter (by simp [h3]) _

theorem pass_distinct (model : String) (raw : Members) : Distinct (passBody model raw) :=
  distinct_put (distinct_without (distinct_filter (uniq_distinct raw)))

/-! ## The laws -/

theorem slots_mem (a : Bool) (r : Members) (s : Impl.Edge.Sealed) : s ∈ nativeSlots a r ↔
    ∃ v ∈ elems "input" (uniq r), ∃ m, members v = some m ∧ Sealing m s := by
  simp only [slots_eq, slotsOf, List.mem_filterMap, Option.bind_eq_some_iff, sealing_iff]

theorem private_without {ks : List String} {ms : Members} (h : ¬ Private (object ms)) :
    ¬ Private (object (without ks ms)) := by
  rw [private_object] at h ⊢
  exact fun ⟨m, hm, hk⟩ => h ⟨m, (mem_without.mp hm).1, hk⟩

theorem becomes_sent {a : Bool} {read : String → Option Json} {opened : List (Impl.Edge.Sealed × Option String)}
    {v x : Json} (h : Becomes a read opened v (some x)) : Sent read opened x := by
  have ht : ∀ {m : Members}, typeOf m ≠ "reasoning" → typeOf (without ["id"] m) ≠ "reasoning" := by
    intro m hm
    simpa [typeOf, getStr, get_without] using hm
  cases h with
  | original _ _ hs ho _ => exact .original hs ho
  | own _ h1 h2 _ => exact .own (ht h1) (private_without h2) (by simp [get_without])
  | approval _ h1 h2 hf hs hk ha =>
    exact .approval (ht h1) (private_without h2) (by simp [get_without])
      (by rcases approvalIn_cases hf with rfl | rfl <;> simp) hs hk ha

theorem prepare_sent {a : Bool} {r out : Members} {os : List (Option String)} {read : String → Option Json}
    (h : nativePrepare a r os read = some out) :
    ∀ x ∈ elems "input" out, Sent read ((nativeSlots a r).zip os) x := by
  intro x hx
  obtain ⟨v, -, hr⟩ := (prepare_input h).mem x hx
  exact becomes_sent hr

theorem prepare_unopened {a : Bool} {r out : Members} {os : List (Option String)} {read : String → Option Json}
    (h : nativePrepare a r os read = some out) (hn : ∀ o ∈ os, o = none) :
    ∀ x ∈ elems "input" out, x.getStr "type" ≠ some "reasoning" := by
  intro x hx ht
  obtain ⟨s, p, -, hm, -⟩ := prepare_reasoning h x hx ht
  exact absurd (hn _ (List.of_mem_zip hm).2) (by simp)

theorem states_none (r : Members) : routeSlots r = none ↔
    ∃ k ∈ ["messages", "input"], ∃ v ∈ elems k (uniq r), ∃ m, members v = some m ∧ Clear m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, ← allSeals_none,
    routeSlots_eq]
  cases allSeals (elems "messages" (uniq r)) <;> cases allSeals (elems "input" (uniq r)) <;> simp

theorem continues_opened {opened : List (Impl.Edge.Sealed × Option String)} {v x : Json}
    (h : Continues opened v (some x)) {m : Members} (hm : members x = some m) : Opened opened m := by
  cases h with
  | other hv => rw [hv] at hm; cases hm
  | item hv hc =>
    rename_i m0 y
    rw [members_object hc.distinct] at hm
    cases hm
    refine ⟨fun b hb hg => ?_, fun ht => ?_⟩
    · cases h0 : (get "provant" m0).bind members with
      | none => rw [hc.none h0, h0] at hb; cases hb
      | some b0 =>
        obtain ⟨b', h1, h2, -, h4, h5⟩ := hc.block b0 h0
        rw [h1, Option.bind_some, members_object h2] at hb
        cases hb
        cases h6 : isSet "route" b0 with
        | false => rw [isSet_congr (h4 h6), h6] at hg; cases hg
        | true =>
          obtain ⟨s, p, h7, h8, h9, -, h10⟩ := h5 h6
          exact ⟨s, p, h7, h8, h9, h10⟩
    · have ht0 : typeOf m0 = "reasoning" := by
        rw [← ht]; unfold typeOf getStr; rw [hc.rest "type" (by simp)]
      rcases hc.content with ⟨s, p, h1, h2, h3, -, -, h4⟩ | ⟨h1, h2⟩
      · exact .inl ⟨s, p, h1, h2, h3, h4⟩
      · have he : getStr "encrypted_content" m = getStr "encrypted_content" m0 := by unfold getStr; rw [h1]
        rw [he]; exact .inr (h2 ht0).symm

theorem fixed_names : ∀ k ∈ ["model", "messages", "input", "stream", "store", "tools", "provider", "max_tokens"],
    ∀ w, k.map fold ∉ writable w := by
  have h : ∀ k ∈ ["model", "messages", "input", "stream", "store", "tools", "provider", "max_tokens"],
      k.map fold = k := by
    intro k hk
    rw [← String.toList_inj, String.toList_map]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro k hk w
  rw [h k hk]
  revert k
  cases w <;> decide

theorem correct : Correct nativeSlots nativePrepare routeSlots routeOpen reservedField singleCandidate
    identityOf applyEdits passBody where
  seals := slots_mem
  stateless _ _ _ _ _ h := ⟨(prepare_rest h).2.1, (prepare_rest h).2.2.1, (prepare_rest h).2.2.2.1⟩
  reasoning _ _ _ _ _ h := prepare_reasoning h
  unopened _ _ _ _ _ h := prepare_unopened h
  sent _ _ _ _ _ h := prepare_sent h
  input _ _ _ _ _ h := prepare_input h
  rest _ _ _ _ _ h := ⟨(prepare_rest h).1, (prepare_rest h).2.2.2.2⟩
  returns _ _ _ _ _ _ m _ _ held h hv hm ht he hl ho hr hc hs :=
    ⟨over held (bound m), prepare_returns h hv hm ht he hl ho hr hc hs, fun k => get_over k held _⟩
  accepts _ _ _ _ h0 h1 h2 h3 hi := prepare_accepts h0 h1 h2 h3 hi
  clear := states_none
  opens := open_accepts
  opened r os ss out hs h k hk x hx m hm := by
    obtain ⟨ss', -, h1, -, -, -, -, h2⟩ := open_spec h
    cases hs.symm.trans h1
    obtain ⟨v, -, hr⟩ := (h2 k hk).mem x hx
    exact continues_opened hr hm
  continued r os ss out hs h := by
    obtain ⟨ss', -, h1, -, -, h2, h3, h4⟩ := open_spec h
    cases hs.symm.trans h1
    exact ⟨h2, h3, h4⟩
  reserved r := by
    rw [← Bool.not_eq_true, reserved_iff]
    simp only [not_exists, not_and, ne_eq, Classical.or_iff_not_imp_left]
  single := single_iff
  identity := identity_iff
  keeps _ _ _ _ _ h _ hk := edits_keep h hk
  fixed w _ _ _ _ h k hk := edits_keep h (fixed_names k hk w)
  groups _ _ _ _ _ h _ _ hg _ hk := edits_group h hg hk
  distinct _ _ _ _ _ h := edits_distinct h
  untouched _ _ _ _ _ _ h hk hn := edits_untouched h hk hn
  last _ _ _ _ _ _ _ h hp := edits_last h hp
  authorized _ _ _ _ _ h e he hn _ _ hc := by
    obtain ⟨_, _, h1⟩ := edits_each h e he
    exact edit_identity h1 hc hn
  edits _ _ _ _ h hg := edits_accept h hg
  pass model r := ⟨pass_distinct model r, fun k => pass_get model k r⟩

end Edge.Request
