import Spec
import Impl.Sha256
import Std.Data.HashSet
import Std.Data.HashMap
/-
Impl.Router: one routing decision.

`route q` checks the config with its route trees in the basis (every sugar expanded) and decides
with the random number reduced to [0, 2^32).

The route state is signed and verified with `hmacFast`: HMAC-SHA-256 over the UInt32 SHA-256 of
`Impl.Sha256`, proved equal to `Spec.hmac` on bytes (`hmacFast_eq`). The decision functions below
are the specification's with that signature; each is proved equal to its specification.

The config check runs as `checkFast`: providers, models, deployment ids and routes put in hash
sets once (`CheckFast.idx`), every reference and every leaf looked up there, distinct names found
with a hash set of the names seen; only a config that does not pass is checked again by
`Config.check`, for its first problem and path (`checkFast_eq`).

Each decision looks up deployments, providers, models and health rows in hash maps built once
for it (`DecideFast.look`, each lookup proved equal to the list lookup it replaces), keeps the
failed deployments in a hash set, and computes once per leaf whether a fresh choice admits it;
`decideFast_eq`: the same decision as `decideRouteF`.

Contract: `route_eq`: for every query, what `Spec.answer (.route q)` shows.
-/
namespace Impl.CheckFast
open Spec

/-- The names a config defines, each in a hash set built once. -/
structure Idx where
  deps : Std.HashSet String
  provs : Std.HashSet String
  models : Std.HashSet String
  routes : Std.HashSet String

def idx (c : Config) : Idx :=
  { deps := Std.HashSet.ofList (c.deployments.map (·.id)),
    provs := Std.HashSet.ofList (c.providers.map (·.name)),
    models := Std.HashSet.ofList (c.models.map (·.name)),
    routes := Std.HashSet.ofList (c.routes.map (·.name)) }

/-- What the index promises: every name it contains is found by the config's lookups. -/
structure Good (c : Config) (x : Idx) : Prop where
  deps : ∀ d, x.deps.contains d = true → (c.deployment? d).isSome
  provs : ∀ n, x.provs.contains n = true → (c.provider? n).isSome
  models : ∀ n, x.models.contains n = true → (c.model? n).isSome
  routes : ∀ n, x.routes.contains n = true → (c.route? n).isSome

theorem find_of_contains {α : Type} (l : List α) (f : α → String) (n : String)
    (h : (Std.HashSet.ofList (l.map f)).contains n = true) : (l.find? (f · == n)).isSome := by
  rw [Std.HashSet.contains_ofList] at h
  rw [List.find?_isSome]
  have h2 := List.contains_iff_mem.mp h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h2
  exact ⟨a, ha, by simp⟩

theorem idx_good (c : Config) : Good c (idx c) where
  deps d h := find_of_contains c.deployments (·.id) d h
  provs n h := find_of_contains c.providers (·.name) n h
  models n h := find_of_contains c.models (·.name) n h
  routes n h := find_of_contains c.routes (·.name) n h

def condOk : Cond → Bool
  | .priceInAtMost r | .priceOutAtMost r => r.den != 0
  | .not a => condOk a
  | .and a b | .or a b => condOk a && condOk b
  | _ => true

theorem condOk_sound : ∀ (cd : Cond), condOk cd = true → ∀ p, Check.cond p cd = none
  | .always, _, _ => rfl
  | .needs _, _, _ => rfl
  | .inputAtLeast _, _, _ => rfl
  | .priceInAtMost r, h, p => by
    simp only [condOk, bne_iff_ne, ne_eq] at h
    simp [Check.cond, Check.ratio, h]
  | .priceOutAtMost r, h, p => by
    simp only [condOk, bne_iff_ne, ne_eq] at h
    simp [Check.cond, Check.ratio, h]
  | .latencyAtMost _, _, _ => rfl
  | .key _, _, _ => rfl
  | .keyTag _, _, _ => rfl
  | .classifier _, _, _ => rfl
  | .turnBoundary, _, _ => rfl
  | .toolLoop, _, _ => rfl
  | .budget _ _ _, _, _ => rfl
  | .not a, h, p => by
    simp only [condOk] at h
    simp only [Check.cond]
    exact condOk_sound a h p
  | .and a b, h, p => by
    simp only [condOk, Bool.and_eq_true] at h
    simp only [Check.cond, condOk_sound a h.1, condOk_sound b h.2]
    rfl
  | .or a b, h, p => by
    simp only [condOk, Bool.and_eq_true] at h
    simp only [Check.cond, condOk_sound a h.1, condOk_sound b h.2]
    rfl

def leafOk (x : Idx) : Leaf → Bool
  | .deployment d => x.deps.contains d
  | .model m => x.models.contains m

theorem leafOk_sound {c : Config} {x : Idx} (hx : Good c x) (l : Leaf) (h : leafOk x l = true)
    (p : String) : Check.leaf c p l = none := by
  cases l with
  | deployment d => simp [Check.leaf, hx.deps d h]
  | model m => simp [Check.leaf, hx.models m h]

mutual
def stOk (x : Idx) : Strategy → Bool
  | .leaf l | .single l => leafOk x l
  | .ref r => x.routes.contains r
  | .guard cd s => condOk cd && stOk x s
  | .first os | .fallback os => optsOk x os && (match os with | .nil => false | _ => true)
  | .weighted ws | .loadbalance ws => wsOk x ws && (match ws with | .nil => false | _ => true)
  | .conditional bs os => (match bs with | .nil => false | _ => true) && brOk x bs && optsOk x os
  | .decisionModel _ cs os => (match cs with | .nil => false | _ => true) && chOk x cs && optsOk x os
def optsOk (x : Idx) : Strategy.Options → Bool
  | .nil => true
  | .cons s t => stOk x s && optsOk x t
def wsOk (x : Idx) : Strategy.Weights → Bool
  | .nil => true
  | .cons w s t => w.den != 0 && w.num != 0 && stOk x s && wsOk x t
def brOk (x : Idx) : Strategy.Branches → Bool
  | .nil => true
  | .cons cd s t => condOk cd && stOk x s && brOk x t
def chOk (x : Idx) : Strategy.Choices → Bool
  | .nil => true
  | .cons _ s t => stOk x s && chOk x t
end

mutual
theorem stOk_sound {c : Config} {x : Idx} (hx : Good c x) : ∀ (s : Strategy), stOk x s = true → ∀ p, Check.strategy c p s = none
  | .leaf l, h, p => leafOk_sound hx l h p
  | .single l, h, p => leafOk_sound hx l h p
  | .ref r, h, p => by simp [Check.strategy, hx.routes r h]
  | .guard cd s, h, p => by
    simp only [stOk, Bool.and_eq_true] at h
    simp only [Check.strategy, condOk_sound cd h.1, stOk_sound hx s h.2]
    rfl
  | .first os, h, p => by
    simp only [stOk, Bool.and_eq_true] at h
    simp only [Check.strategy]
    exact optsOk_sound hx os h.1 _ 0 (Or.inl (by intro e; subst e; simp at h))
  | .fallback os, h, p => by
    simp only [stOk, Bool.and_eq_true] at h
    simp only [Check.strategy]
    exact optsOk_sound hx os h.1 _ 0 (Or.inl (by intro e; subst e; simp at h))
  | .weighted ws, h, p => by
    simp only [stOk, Bool.and_eq_true] at h
    simp only [Check.strategy]
    exact wsOk_sound hx ws h.1 _ 0 (Or.inl (by intro e; subst e; simp at h))
  | .loadbalance ws, h, p => by
    simp only [stOk, Bool.and_eq_true] at h
    simp only [Check.strategy]
    exact wsOk_sound hx ws h.1 _ 0 (Or.inl (by intro e; subst e; simp at h))
  | .conditional bs os, h, p => by
    cases bs with
    | nil => simp [stOk] at h
    | cons cd s t =>
      simp only [stOk, Bool.and_eq_true, Bool.true_and] at h
      simp only [Check.strategy]
      rw [brOk_sound hx (.cons cd s t) h.1 _ 0, optsOpt_sound hx os h.2 _ 0]
      rfl
  | .decisionModel n cs os, h, p => by
    cases cs with
    | nil => simp [stOk] at h
    | cons a s t =>
      simp only [stOk, Bool.and_eq_true, Bool.true_and] at h
      simp only [Check.strategy]
      rw [chOk_sound hx (.cons a s t) h.1 _ 0, optsOpt_sound hx os h.2 _ 0]
      rfl
theorem optsOk_sound {c : Config} {x : Idx} (hx : Good c x) : ∀ (os : Strategy.Options), optsOk x os = true →
    ∀ p i, (os ≠ .nil ∨ i ≠ 0) → Check.options c p i os = none
  | .nil, _, p, i, hi => by
    have : i ≠ 0 := by
      rcases hi with h | h
      · exact absurd rfl h
      · exact h
    simp [Check.options, this]
  | .cons s t, h, p, i, _ => by
    simp only [optsOk, Bool.and_eq_true] at h
    simp only [Check.options, stOk_sound hx s h.1,
      optsOk_sound hx t h.2 p (i + 1) (Or.inr (Nat.succ_ne_zero i))]
    rfl
theorem optsOpt_sound {c : Config} {x : Idx} (hx : Good c x) : ∀ (os : Strategy.Options), optsOk x os = true →
    ∀ p i, Check.optionsOpt c p i os = none
  | .nil, _, p, i => rfl
  | .cons s t, h, p, i => by
    simp only [optsOk, Bool.and_eq_true] at h
    simp only [Check.optionsOpt, stOk_sound hx s h.1, optsOpt_sound hx t h.2 p (i + 1)]
    rfl
theorem wsOk_sound {c : Config} {x : Idx} (hx : Good c x) : ∀ (ws : Strategy.Weights), wsOk x ws = true →
    ∀ p i, (ws ≠ .nil ∨ i ≠ 0) → Check.weights c p i ws = none
  | .nil, _, p, i, hi => by
    have : i ≠ 0 := by
      rcases hi with h | h
      · exact absurd rfl h
      · exact h
    simp [Check.weights, this]
  | .cons w s t, h, p, i, _ => by
    simp only [wsOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have hw : Check.weight (Check.idx p i) w = none := by
      simp [Check.weight, h.1.1.1, h.1.1.2]
    simp only [Check.weights, hw, stOk_sound hx s h.1.2,
      wsOk_sound hx t h.2 p (i + 1) (Or.inr (Nat.succ_ne_zero i))]
    rfl
theorem brOk_sound {c : Config} {x : Idx} (hx : Good c x) : ∀ (bs : Strategy.Branches), brOk x bs = true →
    ∀ p i, Check.branches c p i bs = none
  | .nil, _, p, i => rfl
  | .cons cd s t, h, p, i => by
    simp only [brOk, Bool.and_eq_true] at h
    simp only [Check.branches, condOk_sound cd h.1.1, stOk_sound hx s h.1.2, brOk_sound hx t h.2 p (i + 1)]
    rfl
theorem chOk_sound {c : Config} {x : Idx} (hx : Good c x) : ∀ (cs : Strategy.Choices), chOk x cs = true →
    ∀ p i, Check.choices c p i cs = none
  | .nil, _, p, i => rfl
  | .cons _ s t, h, p, i => by
    simp only [chOk, Bool.and_eq_true] at h
    simp only [Check.choices, stOk_sound hx s h.1, chOk_sound hx t h.2 p (i + 1)]
    rfl
end

/-! ## Distinct names, with a hash set of the names seen -/

def nodupGo (seen : Std.HashSet String) : List String → Bool
  | [] => true
  | n :: t => !seen.contains n && nodupGo (seen.insert n) t

theorem nodupGo_sound : ∀ (l : List String) (seen : Std.HashSet String), nodupGo seen l = true →
    l.Nodup ∧ ∀ y ∈ l, seen.contains y = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | n :: t, seen, h => by
    simp only [nodupGo, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨ht, hall⟩ := nodupGo_sound t (seen.insert n) h.2
    have hne : ∀ y ∈ t, y ≠ n ∧ seen.contains y = false := by
      intro y hy
      have := hall y hy
      rw [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at this
      refine ⟨?_, this.2⟩
      intro e
      subst e
      simp at this
    refine ⟨List.nodup_cons.mpr ⟨fun hn => (hne n hn).1 rfl, ht⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with e | hy
    · subst e; exact h.1
    · exact (hne y hy).2

def nodup (l : List String) : Bool := nodupGo ∅ l

theorem nodup_sound (l : List String) (h : nodup l = true) : l.Nodup := (nodupGo_sound l ∅ h).1

/-! ## The whole check, valid or not -/

theorem first_none (l : List (Option ConfigError)) (h : ∀ x ∈ l, x = none) : Check.first l = none := by
  have : l.filterMap id = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro a ha
    simp [h a ha]
  simp [Check.first, this]

theorem dup_none (path : String → String) (names : List String) (h : nodup names = true) :
    Check.dup path names = none := by
  simp [Check.dup, nodup_sound names h]

def optOk : Option Ratio → Bool
  | some r => r.den != 0
  | none => true

theorem optOk_sound (p : String) (o : Option Ratio) (h : optOk o = true) : Check.optRatio p o = none := by
  cases o with
  | none => rfl
  | some r =>
    simp only [optOk, bne_iff_ne, ne_eq] at h
    simp [Check.optRatio, Check.ratio, h]

def classNames : List String := errorClasses.map ErrorClass.name

def depOk (x : Idx) (d : DeploymentCfg) : Bool :=
  x.provs.contains d.provider && x.models.contains d.model && optOk d.timeout && optOk d.ttftTimeout

def routeOk (c : Config) (x : Idx) (r : RouteCfg) : Bool :=
  r.on.all (classNames.contains ·) && stOk x r.strategy && !Check.cyclic c r.name

def keyOk (x : Idx) (k : KeyCfg) : Bool :=
  k.routes.all (x.routes.contains ·) && optOk (k.budget.map (·.usd))

/-- `true`: the config passes the check. Every name looked up in a hash set built once. -/
def ok (c : Config) : Bool :=
  let x := idx c.plain
  c.version == 1 && nodup (c.providers.map (·.name)) && nodup (c.models.map (·.name))
    && c.models.all (fun m => (Check.model m).isNone)
    && nodup (c.deployments.map (·.id)) && c.deployments.all (depOk x)
    && nodup (c.routes.map (·.name)) && c.routes.all (routeOk c.plain x)
    && nodup (c.keys.map (·.name)) && c.keys.all (keyOk x)

theorem plain_deployments (c : Config) : c.plain.deployments = c.deployments := rfl

theorem take_not_contains (l : List DeploymentCfg) (d : DeploymentCfg) (i : Nat)
    (hn : (l.map (·.id)).Nodup) (hi : l[i]? = some d) :
    ((l.take i).map (·.id)).contains d.id = false := by
  have hl : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
  have hd : d ∈ l.drop i := by
    rw [List.mem_iff_getElem?]
    exact ⟨0, by simp [hi]⟩
  rw [hl, List.map_append, List.nodup_append] at hn
  apply Bool.eq_false_iff.mpr
  intro hc
  have h1 := List.contains_iff_mem.mp hc
  exact hn.2.2 _ h1 _ (List.mem_map_of_mem hd) rfl

theorem ok_sound (c : Config) (h : ok c = true) : c.check = none := by
  have hx := idx_good c.plain
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hp⟩, hm⟩, hmods⟩, hdn⟩, hdeps⟩, hrn⟩, hroutes⟩, hkn⟩, hkeys⟩ := h
  unfold Config.check
  apply first_none
  intro o ho
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at ho
  rcases ho with ((((((ho | ho | ho) | ⟨m, hm', rfl⟩) | ⟨⟨d, i⟩, hdi, rfl⟩) | ho) | ⟨r, hr, rfl⟩) | ho) | ⟨k, hk, rfl⟩
  · subst ho; simp [hv]
  · subst ho; exact dup_none _ _ hp
  · subst ho; exact dup_none _ _ hm
  · have := hmods m hm'
    simpa using this
  · have hi := List.mk_mem_zipIdx_iff_getElem?.mp hdi
    have hd := hdeps d (List.mem_of_getElem? hi)
    simp only [depOk, Bool.and_eq_true] at hd
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hd
    simp only [Check.deployment, plain_deployments]
    apply first_none
    simp only [hx.provs _ h1, hx.models _ h2, take_not_contains _ d i (nodup_sound _ hdn) hi,
      optOk_sound _ _ h3, optOk_sound _ _ h4]
    simp
  · subst ho; exact dup_none _ _ hrn
  · have hr2 := hroutes r hr
    simp only [routeOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hr2
    obtain ⟨⟨h1, h2⟩, h3⟩ := hr2
    simp only [Check.route]
    apply first_none
    intro o ho
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with ⟨n, hn, rfl⟩ | ho | ho
    · have := h1 n hn
      simp only [classNames] at this
      simp only [this, ite_true]
    · subst ho; exact stOk_sound hx _ h2 _
    · subst ho; simp [h3]
  · subst ho; exact dup_none _ _ hkn
  · have hk2 := hkeys k hk
    simp only [keyOk, Bool.and_eq_true, List.all_eq_true] at hk2
    obtain ⟨h1, h2⟩ := hk2
    simp only [Check.key]
    apply first_none
    intro o ho
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with ⟨n, hn, rfl⟩ | ho
    · simp [hx.routes n (h1 n hn)]
    · subst ho
      cases hb : k.budget with
      | none => rfl
      | some b =>
        rw [hb] at h2
        exact optOk_sound _ _ h2

end Impl.CheckFast

namespace Impl

/-- The config check: the hash-indexed pass first; only a config it does not pass is checked
again by `Config.check`, for the first problem and its path. -/
def checkFast (c : Spec.Config) : Option Spec.ConfigError :=
  if CheckFast.ok c then none else c.check

theorem checkFast_eq (c : Spec.Config) : checkFast c = c.check := by
  unfold checkFast
  split
  · next h => exact (CheckFast.ok_sound c h).symm
  · rfl

end Impl

namespace Impl

open Spec

/-! ## HMAC over the fast SHA-256 -/

def hmacFast (key msg : List Nat) : List Nat :=
  let k := if key.length > 64 then Impl.Sha256.digest key else key
  let k := k ++ List.replicate (64 - k.length) 0
  Impl.Sha256.digest (k.map (· ^^^ 0x5c) ++ Impl.Sha256.digest (k.map (· ^^^ 0x36) ++ msg))

theorem bytesBE_bytes (len n : Nat) : Impl.Sha256.Bytes (Spec.Sha256.bytesBE len n) := by
  intro x hx
  simp only [Spec.Sha256.bytesBE, List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact Nat.mod_lt _ (by decide)

theorem digest_bytes (m : List Nat) : Impl.Sha256.Bytes (Impl.Sha256.digest m) := by
  intro x hx
  simp only [Impl.Sha256.digest, List.mem_flatMap] at hx
  obtain ⟨w, _, hw⟩ := hx
  exact bytesBE_bytes 4 w x hw

theorem xor_bytes (k : List Nat) (hk : Impl.Sha256.Bytes k) (c : Nat) (hc : c < 256) :
    Impl.Sha256.Bytes (k.map (· ^^^ c)) := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have h1 : y < 2 ^ 8 := hk y hy
  have h2 : c < 2 ^ 8 := hc
  exact Nat.xor_lt_two_pow h1 h2

theorem append_bytes (a b : List Nat) (ha : Impl.Sha256.Bytes a) (hb : Impl.Sha256.Bytes b) :
    Impl.Sha256.Bytes (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem replicate_bytes (n : Nat) : Impl.Sha256.Bytes (List.replicate n 0) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  decide

theorem hmacFast_eq (key msg : List Nat) (hk : Impl.Sha256.Bytes key) (hm : Impl.Sha256.Bytes msg) :
    hmacFast key msg = Spec.hmac key msg := by
  have hk1 : (if key.length > 64 then Impl.Sha256.digest key else key)
      = (if key.length > 64 then Spec.Sha256.digest key else key) := by
    split
    · exact Impl.Sha256.digest_eq key hk
    · rfl
  have hb1 : Impl.Sha256.Bytes (if key.length > 64 then Impl.Sha256.digest key else key) := by
    split
    · exact digest_bytes key
    · exact hk
  simp only [hmacFast, Spec.hmac]
  rw [← hk1]
  generalize (if key.length > 64 then Impl.Sha256.digest key else key) = k0 at hb1 ⊢
  have hp : Impl.Sha256.Bytes (k0 ++ List.replicate (64 - k0.length) 0) :=
    append_bytes _ _ hb1 (replicate_bytes _)
  generalize k0 ++ List.replicate (64 - k0.length) 0 = k at hp ⊢
  have hi : Impl.Sha256.Bytes (k.map (· ^^^ 0x36) ++ msg) :=
    append_bytes _ _ (xor_bytes k hp _ (by decide)) hm
  rw [Impl.Sha256.digest_eq _ hi]
  have ho : Impl.Sha256.Bytes (k.map (· ^^^ 0x5c) ++ Spec.Sha256.digest (k.map (· ^^^ 0x36) ++ msg)) := by
    rw [← Impl.Sha256.digest_eq _ hi]
    exact append_bytes _ _ (xor_bytes k hp _ (by decide)) (digest_bytes _)
  rw [Impl.Sha256.digest_eq _ ho]

theorem utf8Bytes_bytes (s : String) : Impl.Sha256.Bytes (Spec.utf8Bytes s) :=
  Impl.Sha256.flat_bytes s.toList

def signFast (secret : String) (s : RouteState) : String :=
  s.text ++ "." ++ Spec.Sha256.hex (hmacFast (utf8Bytes secret) (utf8Bytes s.text))

theorem signFast_eq : signFast = RouteState.sign := by
  funext secret s
  show s.text ++ "." ++ Spec.Sha256.hex (hmacFast (utf8Bytes secret) (utf8Bytes s.text)) = _
  rw [hmacFast_eq _ _ (utf8Bytes_bytes secret) (utf8Bytes_bytes s.text)]
  rfl

/-! ## The decision with the fast signature -/

def readStateF (secret : String) (x : String) : Option RouteState :=
  match StateText.parse x with
  | some s => if signFast secret s = x then some s else none
  | none => none

theorem readStateF_eq : readStateF = readState := by
  funext secret x
  unfold readStateF
  rw [signFast_eq]
  rfl

def stateForF (q : RouteQuery) (rc : RouteCfg) (d : String) (feat : Json → Features) : String :=
  signFast q.secret ⟨rc.name, d, (feat q.request).toolLoop⟩

def toTargetF (q : RouteQuery) (rc : RouteCfg) (mk : Target → String → Decision) (d : String)
    (feat : Json → Features) : Decision :=
  match q.config.target? d with
  | some t => mk t (stateForF q rc d feat)
  | none => Decision.refuse (.noTarget [⟨d, .notInOrder⟩])

theorem toTargetF_eq : toTargetF = @toTarget := by
  funext q rc mk d feat
  simp only [toTargetF, toTarget, stateForF, RouteQuery.stateFor, signFast_eq]
  rfl

def keptF (q : RouteQuery) (rc : RouteCfg) (feat : Json → Features) : Option String :=
  let ls := (leaves (q.config.tree rc)).eraseDups
  (((carriedState q.request).bind (readStateF q.secret)).filter
    fun s => s.route == rc.name && ls.contains s.current).bind fun s =>
      if keeps rc.stick (feat q.request).turnBoundary then some s.current else none

theorem keptF_eq : keptF = @RouteQuery.kept := by
  funext q rc feat
  simp only [keptF, RouteQuery.kept, readStateF_eq]

def decideRouteF (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (k : KeyCfg) (rc : RouteCfg) (ov : Overrides)
    (feat : Json → Features) : Decision :=
  let K := q.knowB B k ov feat
  let tree := q.config.tree rc
  let ls := (leaves tree).eraseDups
  match q.attempts.getLast? with
  | none =>
    match (keptF q rc feat).filter fun d => (K.reason d).isNone with
    | some d => toTargetF q rc .send d feat
    | none =>
      match K.fresh (K.admits q.failed) q.u tree with
      | some d => toTargetF q rc .send d feat
      | none => .refuse (.noTarget (ls.filterMap fun d => (K.reason d).map (⟨d, ·⟩)))
  | some a =>
    if rc.on.contains a.error.cls.name then
      if !ov.allowFallbacks then .refuse (.exhausted q.attempts.length a.error)
      else match K.fresh (K.admits q.failed) q.u tree with
        | some d => toTargetF q rc (.next a.deployment) d feat
        | none => .refuse (.exhausted q.attempts.length a.error)
    else if a.error.retryable && (q.failed.count a.deployment ≤ rc.retries)
        && ls.contains a.deployment && (K.reason a.deployment).isNone then toTargetF q rc .retry a.deployment feat
    else .refuse (.exhausted q.attempts.length a.error)

theorem decideRouteF_eq : decideRouteF = @decideRouteB := by
  funext B q k rc ov feat
  simp only [decideRouteF, decideRouteB, keptF_eq, toTargetF_eq]
  rfl

end Impl

namespace Impl.DecideFast
open Spec

/-- A list as a hash map by `key`, the first element of each key winning (as `find?`): the list is
read from its end in a loop, every element inserted over those after it (no stack frame per
element). -/
def mapOf {α : Type} (key : α → String) (l : List α) : Std.HashMap String α :=
  l.reverse.foldl (fun m x => m.insert (key x) x) ∅

theorem mapOf_nil {α : Type} (key : α → String) : mapOf key [] = ∅ := rfl

theorem mapOf_cons {α : Type} (key : α → String) (x : α) (t : List α) :
    mapOf key (x :: t) = (mapOf key t).insert (key x) x := by
  simp only [mapOf, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem mapOf_get {α : Type} (key : α → String) : ∀ (l : List α) (d : String),
    (mapOf key l)[d]? = l.find? (fun x => key x == d)
  | [], d => by simp [mapOf_nil]
  | x :: t, d => by
    simp only [mapOf_cons, Std.HashMap.getElem?_insert, List.find?_cons]
    rw [mapOf_get key t d]
    by_cases h : key x = d
    · simp [h]
    · have hb : (key x == d) = false := by simp [h]
      rw [hb]
      rfl

/-- The config's deployments, providers and models and the health rows, each in a hash map. -/
structure Look where
  deps : Std.HashMap String DeploymentCfg
  provs : Std.HashMap String ProviderCfg
  models : Std.HashMap String ModelCfg
  health : Std.HashMap String HealthEntry

def look (c : Config) (h : List HealthEntry) : Look :=
  ⟨mapOf (·.id) c.deployments, mapOf (·.name) c.providers, mapOf (·.name) c.models,
    mapOf (·.deployment) h⟩

def Look.info (x : Look) (d : String) : Option (DeploymentCfg × ProviderCfg × ModelCfg) := do
  let dep ← x.deps[d]?
  let p ← x.provs[dep.provider]?
  let m ← x.models[dep.model]?
  pure (dep, p, m)

theorem deps_eq (c : Config) (h : List HealthEntry) (d : String) :
    (look c h).deps[d]? = c.deployment? d := mapOf_get _ _ _

theorem info_eq (c : Config) (h : List HealthEntry) (d : String) :
    (look c h).info d = c.info d := by
  simp only [Look.info, Config.info, deps_eq]
  cases c.deployment? d with
  | none => rfl
  | some dep =>
    show (do let p ← (look c h).provs[dep.provider]?; let m ← (look c h).models[dep.model]?; pure (dep, p, m))
      = (do let p ← c.provider? dep.provider; let m ← c.model? dep.model; pure (dep, p, m))
    rw [show (look c h).provs[dep.provider]? = c.provider? dep.provider from mapOf_get _ _ _,
      show (look c h).models[dep.model]? = c.model? dep.model from mapOf_get _ _ _]

theorem entry_eq (K : Know) (d : String) : (look K.config K.health).health[d]? = K.entry d :=
  mapOf_get _ _ _

def unfit (x : Look) (K : Know) (d : String) : Option SkipReason :=
  match x.info d with
  | none => some .notInOrder
  | some (_, p, m) =>
    let f := K.features
    let o := K.overrides
    match f.needs.find? (!m.capabilities.has ·) with
    | some c => some (.missing c)
    | none =>
    if m.capabilities.context < f.estimate then some (.context m.capabilities.context f.estimate)
    else if o.requireParameters && !((f.maxTokens.all (· ≤ m.capabilities.maxOutput))
        && f.effort.all m.takes) then some .parameters
    else if o.order.any (fun ps => !ps.contains p.name) then some .notInOrder
    else if o.maxPrompt.any (fun x => Ratio.lt x m.price.input)
        || o.maxCompletion.any (fun x => Ratio.lt x m.price.output) then some .overMaxPrice
    else if o.denyDataCollection && p.dataCollection then some .dataCollection
    else none

theorem unfit_eq (K : Know) (d : String) : unfit (look K.config K.health) K d = K.unfit d := by
  unfold unfit Know.unfit
  rw [info_eq]
  rfl

def unhealthy (x : Look) (K : Know) (d : String) : Option SkipReason :=
  match x.health[d]?, x.deps[d]? with
  | some e, some dep =>
    let recent := (e.failures.filter fun t =>
      decide (t ≤ K.now ∧ K.now - t < K.config.health.cooldownSeconds)).length
    match e.pausedUntil with
    | some t => if K.now < t then some (.paused t) else Know.unhealthy.rest K e dep recent
    | none => Know.unhealthy.rest K e dep recent
  | _, _ => none

theorem unhealthy_eq (K : Know) (d : String) :
    unhealthy (look K.config K.health) K d = K.unhealthy d := by
  unfold unhealthy Know.unhealthy
  rw [entry_eq, deps_eq]
  rfl

def reason (x : Look) (K : Know) (d : String) : Option SkipReason := (unfit x K d).or (unhealthy x K d)

theorem reason_eq (K : Know) : reason (look K.config K.health) K = K.reason := by
  funext d
  simp only [reason, Know.reason, unfit_eq, unhealthy_eq]

/-- `f` on each of `l`, kept in a hash map. -/
def okMap (f : String → Bool) : List String → Std.HashMap String Bool
  | [] => ∅
  | d :: t => (okMap f t).insert d (f d)

theorem okMap_sound (f : String → Bool) : ∀ (l : List String) (d : String) (b : Bool),
    (okMap f l)[d]? = some b → b = f d
  | [], d, b, h => by simp [okMap] at h
  | x :: t, d, b, h => by
    simp only [okMap, Std.HashMap.getElem?_insert] at h
    by_cases hx : x = d
    · subst hx
      simp at h
      exact h.symm
    · simp [hx] at h
      exact okMap_sound f t d b h

/-- `f`, read from the map where it has it. -/
def cached (m : Std.HashMap String Bool) (f : String → Bool) (d : String) : Bool :=
  match m[d]? with
  | some b => b
  | none => f d

theorem cached_eq (f : String → Bool) (l : List String) : cached (okMap f l) f = f := by
  funext d
  unfold cached
  split
  · next b h => exact okMap_sound f l d b h
  · rfl

def admits (x : Look) (K : Know) (failed : Std.HashSet String) (d : String) : Bool :=
  (reason x K d).isNone && !failed.contains d

theorem admits_eq (K : Know) (failed : List String) :
    admits (look K.config K.health) K (Std.HashSet.ofList failed) = K.admits failed := by
  funext d
  simp only [admits, Know.admits, reason_eq, Std.HashSet.contains_ofList]

def target (x : Look) (d : String) : Option Target :=
  (x.info d).map fun (dep, p, m) =>
    ⟨d, p.name, m.name, profileOf dep p m, p.endpoint, p.key, dep.timeout, dep.ttftTimeout⟩

theorem target_eq (c : Config) (h : List HealthEntry) (d : String) :
    target (look c h) d = c.target? d := by
  simp only [target, Config.target?, info_eq]

def toTarget (x : Look) (q : RouteQuery) (rc : RouteCfg) (mk : Target → String → Decision) (d : String)
    (feat : Json → Features) : Decision :=
  match target x d with
  | some t => mk t (stateForF q rc d feat)
  | none => Decision.refuse (.noTarget [⟨d, .notInOrder⟩])

theorem toTarget_eq (q : RouteQuery) (rc : RouteCfg) (mk : Target → String → Decision) (d : String)
    (feat : Json → Features) :
    toTarget (look q.config q.health) q rc mk d feat = toTargetF q rc mk d feat := by
  unfold toTarget toTargetF
  rw [target_eq]

end Impl.DecideFast

namespace Impl
open Spec

/-- `decideRouteF` with every lookup in a hash map built once per decision: deployments,
providers, models and health rows (`DecideFast.look`), the failed deployments in a hash set,
and whether a fresh choice admits a deployment computed once for each leaf of the tree. -/
def decideFast (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (k : KeyCfg) (rc : RouteCfg) (ov : Overrides)
    (feat : Json → Features) : Decision :=
  let K := q.knowB B k ov feat
  let x := DecideFast.look q.config q.health
  let tree := q.config.tree rc
  let ls := (leaves tree).eraseDups
  let adm := DecideFast.admits x K (Std.HashSet.ofList q.failed)
  let ok := DecideFast.cached (DecideFast.okMap adm ls) adm
  match q.attempts.getLast? with
  | none =>
    match (keptF q rc feat).filter fun d => (DecideFast.reason x K d).isNone with
    | some d => DecideFast.toTarget x q rc .send d feat
    | none =>
      match K.fresh ok q.u tree with
      | some d => DecideFast.toTarget x q rc .send d feat
      | none => .refuse (.noTarget (ls.filterMap fun d => (DecideFast.reason x K d).map (⟨d, ·⟩)))
  | some a =>
    if rc.on.contains a.error.cls.name then
      if !ov.allowFallbacks then .refuse (.exhausted q.attempts.length a.error)
      else match K.fresh ok q.u tree with
        | some d => DecideFast.toTarget x q rc (.next a.deployment) d feat
        | none => .refuse (.exhausted q.attempts.length a.error)
    else if a.error.retryable && (q.failed.count a.deployment ≤ rc.retries)
        && ls.contains a.deployment && (DecideFast.reason x K a.deployment).isNone then
      DecideFast.toTarget x q rc .retry a.deployment feat
    else .refuse (.exhausted q.attempts.length a.error)

theorem decideFast_eq (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (k : KeyCfg) (rc : RouteCfg) (ov : Overrides)
    (feat : Json → Features) :
    decideFast B q k rc ov feat = decideRouteF B q k rc ov feat := by
  have hr : DecideFast.reason (DecideFast.look q.config q.health) (q.knowB B k ov feat) = (q.knowB B k ov feat).reason :=
    DecideFast.reason_eq (q.knowB B k ov feat)
  have ha : DecideFast.admits (DecideFast.look q.config q.health) (q.knowB B k ov feat) (Std.HashSet.ofList q.failed)
      = (q.knowB B k ov feat).admits q.failed := DecideFast.admits_eq (q.knowB B k ov feat) q.failed
  simp only [decideFast, decideRouteF, DecideFast.cached_eq, hr, ha, DecideFast.toTarget_eq]

end Impl

namespace Impl
open Spec

def limitsF (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (k : KeyCfg) (rc : RouteCfg) (ov : Overrides)
    (feat : Json → Features) : Decision :=
  if k.rpm.any (· ≤ q.meter.requests) then .refuse (.keyRpmExceeded (k.rpm.getD 0))
  else if k.tpm.any (· ≤ q.meter.tokens) then .refuse (.keyTpmExceeded (k.tpm.getD 0))
  else decideFast B q k rc ov feat

theorem limitsF_eq : limitsF = Spec.decideB.limits := by
  funext B q k rc ov feat
  simp only [limitsF, Spec.decideB.limits, decideFast_eq, decideRouteF_eq]

def decideKeyF (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (k : KeyCfg) (feat : Json → Features) : Decision :=
  match q.request.getStr "model" with
  | none => .refuse (.invalidRequest "model" "a request that names no route")
  | some r =>
    match q.config.route? r with
    | none => .refuse (.unknownRoute r)
    | some rc =>
      if !k.routes.contains r then .refuse (.routeNotAllowed r) else
      match Overrides.read q.config.overrides (q.request.field? "provider") with
      | .error e => .refuse e
      | .ok ov =>
        match k.budget with
        | some b => if Ratio.le b.usd q.meter.spent then .refuse (.budgetExceeded q.meter.spent b.usd)
                    else limitsF B q k rc ov feat
        | none => limitsF B q k rc ov feat

theorem decideKeyF_eq : decideKeyF = Spec.decideB.decideKey := by
  funext B q k feat
  simp only [decideKeyF, Spec.decideB.decideKey, limitsF_eq]
  rfl

def decideF (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (feat : Json → Features := features) : Decision :=
  match q.config.key? q.key with
  | none => .refuse (.unknownKey q.key)
  | some k =>
    match k.expires with
    | some t => if t ≤ q.now then .refuse (.keyExpired t) else decideKeyF B q k feat
    | none => decideKeyF B q k feat

theorem decideF_eq : @decideF = @Spec.decideB := by
  funext B q feat
  simp only [decideF, Spec.decideB, decideKeyF_eq]
  rfl

def routeObsF (q : RouteQuery) : Obs :=
  match checkFast q.config with
  | some e => .invalidConfig e
  | none => .routed (decideF noBudget q)

theorem routeObsF_eq : routeObsF = routeObs := by
  funext q
  simp only [routeObsF, routeObs, Spec.decide, decideF_eq, checkFast_eq]
  rfl

def route (q : Spec.RouteQuery) : Spec.Obs :=
  routeObsF { q with config := q.config.basis, random := q.random % 4294967296 }

theorem route_eq (q : Spec.RouteQuery) :
    route q = Spec.routeObs { q with config := q.config.basis, random := q.random % 4294967296 } := by
  simp only [route, routeObsF_eq]

end Impl
