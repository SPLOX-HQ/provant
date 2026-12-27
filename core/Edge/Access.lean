import Impl.Edge.Access
import Edge.Request
/-
Edge.Access: which callers authorized outside the gateway come in, and as whom (Impl/Edge/Access.lean).
The signature of a token, and that a JSON text can be read in one way only, are the host's to check.
-/
namespace Edge.Access
open Spec Spec.Edge Impl.Edge

/-- The claims let the bearer of a token in at `now`. -/
structure Holds (i : Issuer) (now : Int) (claims : Members) : Prop where
  issuer : get "iss" claims = some (.str i.name)
  lives : ∃ v e, get "exp" claims = some v ∧ whole64 v = some e ∧ now < e
  begun : ∀ v, get "nbf" claims = some v → ∃ n, whole64 v = some n ∧ n ≤ now
  meant : (get "aud" claims = none ∧ i.audience = "") ∨
    ∃ v xs, get "aud" claims = some v ∧ audiences v = some xs ∧ xs ≠ [] ∧
      (∀ x ∈ xs, isName 1024 x = true) ∧ (i.audience = "" ∨ i.audience ∈ xs)

/-- The authority's answer lets `p` use `model`, and has nothing else to say. -/
structure Named (model : String) (answer : Members) (p : Principal) : Prop where
  allowed : get "allowed" answer = some (.bool true)
  model : get "model" answer = some (.str model)
  only : ∀ m ∈ answer, m.1 ∈ grantKeys
  user : get "user" answer = some (.str p.user)
  account : get "account" answer = some (.str p.account)
  attributes : (get "attributes" answer = none ∧ p.attributes = []) ∨
    ∃ v ms, get "attributes" answer = some v ∧ members v = some ms ∧ ms.length ≤ 32 ∧
      ms = p.attributes.map fun a => (a.1, .str a.2)
  userName : isName 256 p.user = true
  /-- Not one of the users the gateway names itself. -/
  foreign : p.user.startsWith ownUser = false
  accountName : isName 256 p.account = true
  names : ∀ a ∈ p.attributes, Impl.Limits.labelName a.1 = true ∧ isName 256 a.2 = true

theorem caller_iff (ms : Members) : caller ms = none ↔ singleCandidate ms = true ∧ reservedField ms = false := by
  unfold caller
  cases singleCandidate ms <;> cases reservedField ms <;> simp

theorem arrival_iff (a : Arrival) : arrival a = none ↔ a.kind ≠ none ∧ a.known = true ∧ a.clear = true ∧
    a.headers.count "idempotency-key" ≤ 1 ∧ (∀ h ∈ serverHeaders, h ∉ a.headers) ∧
    singleCandidate a.members = true ∧ reservedField a.members = false := by
  have headers : a.headers.any serverHeaders.contains = false ↔ ∀ h ∈ serverHeaders, h ∉ a.headers := by
    simp only [List.any_eq_false, List.contains_iff_mem]
    exact ⟨fun h x hx hm => h x hm hx, fun h x hx hm => h x hm hx⟩
  rw [← headers, ← caller_iff]
  unfold arrival
  cases a.kind <;> cases a.known <;> cases a.clear <;> simp
  by_cases n : 1 < a.headers.count "idempotency-key"
  · simp [n, Nat.not_le.mpr n]
  · simp only [n, ↓reduceIte, Nat.not_lt.mp n, true_and]
    cases caller a.members <;> cases a.headers.any serverHeaders.contains <;> simp

theorem begun_iff (now : Int) (o : Option Json) :
    begun now o = true ↔ ∀ v, o = some v → ∃ n, whole64 v = some n ∧ n ≤ now := by
  cases o <;> simp [begun, Option.any_eq_true]

theorem meant_iff (i : Issuer) (o : Option Json) : meant i o = true ↔ (o = none ∧ i.audience = "") ∨
    ∃ v xs, o = some v ∧ audiences v = some xs ∧ xs ≠ [] ∧ (∀ x ∈ xs, isName 1024 x = true) ∧
      (i.audience = "" ∨ i.audience ∈ xs) := by
  cases o <;> simp [meant, Option.any_eq_true, and_assoc]

theorem holds_iff (i : Issuer) (now : Int) (claims : Members) : holds i now claims = true ↔ Holds i now claims := by
  unfold holds
  simp only [Bool.and_eq_true, begun_iff, meant_iff, beq_iff_eq, Option.any_eq_true, Option.bind_eq_some_iff,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h1, e, ⟨v, hv, he⟩, lt⟩, h3⟩, h4⟩
    exact ⟨h1, ⟨v, e, hv, he, lt⟩, h3, h4⟩
  · rintro ⟨h1, ⟨v, e, hv, he, lt⟩, h3, h4⟩
    exact ⟨⟨⟨h1, e, ⟨v, hv, he⟩, lt⟩, h3⟩, h4⟩

theorem attr_iff (m : String × Json) (a : String × String) : attrOf m = some a ↔
    m = (a.1, .str a.2) ∧ Impl.Limits.labelName a.1 = true ∧ isName 256 a.2 = true := by
  obtain ⟨k, v⟩ := m
  obtain ⟨n, s⟩ := a
  unfold attrOf
  cases v <;> simp [Json.str?]
  constructor
  · rintro ⟨⟨h1, h2⟩, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, h1, h2⟩
  · rintro ⟨⟨rfl, rfl⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, rfl, rfl⟩

theorem attrs_iff : ∀ (ms : Members) (as : List (String × String)), ms.mapM attrOf = some as ↔
    ms = as.map (fun a => (a.1, Json.str a.2)) ∧
      ∀ a ∈ as, Impl.Limits.labelName a.1 = true ∧ isName 256 a.2 = true
  | [], as => by cases as <;> simp
  | m :: ms, as => by
    rw [List.mapM_cons]
    cases as with
    | nil => simp [Option.bind_eq_some_iff]
    | cons a as =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        List.cons.injEq, List.map_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨x, hx, xs, hxs, rfl, rfl⟩
        obtain ⟨e, ok⟩ := (attr_iff m x).mp hx
        obtain ⟨es, oks⟩ := (attrs_iff ms xs).mp hxs
        exact ⟨⟨e, es⟩, ok, oks⟩
      · rintro ⟨⟨e, es⟩, ok, oks⟩
        exact ⟨a, (attr_iff m a).mpr ⟨e, ok⟩, as, (attrs_iff ms as).mpr ⟨es, oks⟩, rfl, rfl⟩

theorem attributes_iff (o : Option Json) (as : List (String × String)) : attributesOf o = some as ↔
    ((o = none ∧ as = []) ∨ ∃ v ms, o = some v ∧ members v = some ms ∧ ms.length ≤ 32 ∧
      ms = as.map fun a => (a.1, .str a.2)) ∧
    ∀ a ∈ as, Impl.Limits.labelName a.1 = true ∧ isName 256 a.2 = true := by
  cases o with
  | none =>
    simp only [attributesOf, Option.some.injEq, true_and, reduceCtorEq, false_and, exists_false, or_false]
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl, -⟩; rfl
  | some v =>
    simp only [attributesOf, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, attrs_iff, reduceCtorEq,
      false_and, Option.some.injEq, false_or]
    constructor
    · rintro ⟨ms, hm, le, e, ok⟩; exact ⟨⟨v, ms, rfl, hm, le, e⟩, ok⟩
    · rintro ⟨⟨_, ms, rfl, hm, le, e⟩, ok⟩; exact ⟨ms, hm, le, e, ok⟩

theorem text_iff (o : Option Json) (s : String) : o.bind Json.str? = some s ↔ o = some (.str s) := by
  rcases o with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp [Json.str?]

theorem principal_iff (model : String) (answer : Members) (p : Principal) :
    principalOf model answer = some p ↔ Named model answer p := by
  have only : answer.all (grantKeys.contains ·.1) = true ↔ ∀ m ∈ answer, m.1 ∈ grantKeys := by simp
  unfold principalOf
  split
  · next h =>
    simp only [reduceCtorEq, false_iff]
    intro n
    rcases h with h | h | h
    · exact h n.allowed
    · exact h n.model
    · rw [only.mpr n.only] at h; simp at h
  · next h =>
    simp only [not_or, Decidable.not_not, Bool.not_eq_true', Bool.not_eq_false] at h
    obtain ⟨h1, h2, h3⟩ := h
    split
    · next user account attributes hu ha hs =>
      rw [text_iff] at hu ha
      rw [attributes_iff] at hs
      simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.not_eq_true', Option.some.injEq]
      constructor
      · rintro ⟨⟨⟨n1, n2⟩, n3⟩, rfl⟩
        exact ⟨h1, h2, only.mp h3, hu, ha, hs.1, n1, n2, n3, hs.2⟩
      · intro n
        have e1 : user = p.user := by have := hu.symm.trans n.user; simpa using this
        have e2 : account = p.account := by have := ha.symm.trans n.account; simpa using this
        have e3 : attributes = p.attributes := by
          have := (attributes_iff _ _).mpr hs
          rw [(attributes_iff _ _).mpr ⟨n.attributes, n.names⟩] at this
          exact (Option.some.inj this).symm
        subst e1 e2 e3
        exact ⟨⟨⟨n.userName, n.foreign⟩, n.accountName⟩, rfl⟩
    · next hn =>
      simp only [reduceCtorEq, false_iff]
      intro n
      exact hn _ _ _ ((text_iff _ _).mpr n.user) ((text_iff _ _).mpr n.account)
        ((attributes_iff _ _).mpr ⟨n.attributes, n.names⟩)

theorem admitted_iff (model : String) (status : Nat) (answer : Option Json) (p : Principal) :
    admitted model status answer = .ok p ↔ status = 200 ∧ Named model ((answer.bind members).getD []) p := by
  rw [← principal_iff]
  unfold admitted
  dsimp only
  split
  · next h => simp [h]
  split
  · next h => simp [h]
  split
  · next h =>
    simp only [reduceCtorEq, false_iff, not_and]
    rintro rfl
    have h : get "allowed" ((answer.bind members).getD []) = some (.bool false) := by simpa using h
    simp [principalOf, h]
  · by_cases h : status = 200
    · subst h
      simp only [↓reduceIte, true_and]
      cases principalOf model ((answer.bind members).getD []) <;> simp
    · simp [h]

structure Correct : Prop where
  /-- A request goes on when it asks for a route of an API there is, can be read in one way only, has at
  most one idempotency key and asks for one answer, and nothing in it is a server's to say. -/
  arrival : ∀ a, Impl.Edge.arrival a = none ↔ a.kind ≠ none ∧ a.known = true ∧ a.clear = true ∧
    a.headers.count "idempotency-key" ≤ 1 ∧ (∀ h ∈ serverHeaders, h ∉ a.headers) ∧
    singleCandidate a.members = true ∧ reservedField a.members = false
  /-- A token lets its bearer in exactly while its claims hold. -/
  token : ∀ i now claims, holds i now claims = true ↔ Holds i now claims
  /-- One that has expired never does, whatever else it says. -/
  expired : ∀ i now claims e, get "exp" claims = some (.num e 0) → e ≤ now → holds i now claims = false
  /-- The caller is the one the authority's answer names for this model, and no other answer lets one in. -/
  admitted : ∀ model status answer p, Impl.Edge.admitted model status answer = .ok p ↔
    status = 200 ∧ Named model ((answer.bind members).getD []) p
  /-- What the authority did not say, or not clearly, is a refusal. -/
  refused : ∀ model status answer r, Impl.Edge.admitted model status answer = .error r →
    r.1 ∈ [401, 402, 403, 404, 503] ∧ (status ∉ [200, 401, 402, 403, 404] → r.1 = 503)
  /-- The labels of its calls are the authority's words alone. -/
  labels : ∀ (p : Principal) l, l ∈ p.labels ↔ Impl.Limits.labelName l.1 = true ∧
    (l = ("identity.account", p.account) ∨ ∃ a ∈ p.attributes, l = ("identity.attr." ++ a.1, a.2))
  /-- Two callers share conversations and idempotency keys only when they are one to the operator. -/
  scope : ∀ i i' names (p p' : Principal), p.scope i names = p'.scope i' names ↔
    i = i' ∧ p.user = p'.user ∧ p.account = p'.account ∧
      ∀ k ∈ names, (p.attributes.lookup k).getD "" = (p'.attributes.lookup k).getD ""

theorem scope_iff (f g : String → String) : ∀ names : List String,
    (names.flatMap fun k => [k, f k]) = (names.flatMap fun k => [k, g k]) ↔ ∀ k ∈ names, f k = g k
  | [] => by simp
  | k :: names => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, true_and,
      List.mem_cons, forall_eq_or_imp, scope_iff f g names]

theorem correct : Correct where
  arrival := arrival_iff
  token := holds_iff
  expired i now claims e he le := by
    rw [Bool.eq_false_iff, Ne, holds_iff]
    rintro ⟨-, ⟨v, x, hv, hx, lt⟩, -, -⟩
    rw [he] at hv
    cases hv
    simp only [whole64, Option.ite_none_right_eq_some, Option.some.injEq] at hx
    omega
  admitted := admitted_iff
  refused model status answer r h := by
    unfold Impl.Edge.admitted at h
    dsimp only at h
    split at h
    · next e => cases h; subst e; exact ⟨by decide, fun h => absurd (by decide) h⟩
    split at h
    · next e => cases h; subst e; exact ⟨by decide, fun h => absurd (by decide) h⟩
    split at h
    · next e =>
      cases h
      constructor
      · show (if status = 404 then 404 else 403) ∈ [401, 402, 403, 404, 503]
        split <;> decide
      · intro out
        rcases e with rfl | rfl | ⟨rfl, -⟩ <;> exact absurd (by decide) out
    · split at h
      · cases h
      · cases h; exact ⟨by decide, fun _ => rfl⟩
  labels p l := by
    simp only [Principal.labels, List.mem_filter, List.mem_cons, List.mem_map]
    rw [and_comm]
    simp only [eq_comm (b := l)]
  scope i i' names p p' := by
    simp only [Principal.scope, List.cons.injEq, scope_iff]

end Edge.Access
