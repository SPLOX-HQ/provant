import Impl.Edge.Answer
/-
Edge.Failure: what a client reads of a provider's failure. Under a policy with a rule for every
failure (`Covered`) it is one of the operator's own answers, whatever the provider said.
-/
namespace Edge.Failure
open Spec Spec.Edge Impl.Edge

/-- The operator has an answer for every failure of a provider. -/
def Covered (p : Option Policy) : Prop := ∃ q, p = some q ∧ ∃ r ∈ q.errors, r.statuses = []

/-- An answer the operator wrote. -/
def Written (p : Option Policy) (r : Rule) : Prop := ∃ q, p = some q ∧ r ∈ q.errors

theorem rule_written {p : Option Policy} {n : Nat} {r : Rule} (h : rule p n = some r) :
    Written p r ∧ (r.statuses = [] ∨ n ∈ r.statuses) := by
  simp only [rule, Option.bind_eq_some_iff] at h
  obtain ⟨q, rfl, h⟩ := h
  refine ⟨⟨q, rfl, List.mem_of_find?_eq_some h⟩, ?_⟩
  have := List.find?_some h
  simpa [Rule.takes] using this

/-- The rule that answers is the first that takes the status: a route's own come before the file's
(`Policy.within`). -/
theorem rule_first {q : Policy} {n : Nat} {r : Rule} (h : rule (some q) n = some r) :
    ∃ before after, q.errors = before ++ r :: after ∧ ∀ x ∈ before, x.takes n = false := by
  simp only [rule, Option.bind_some] at h
  obtain ⟨_, before, after, he, hb⟩ := List.find?_eq_some_iff_append.mp h
  exact ⟨before, after, he, fun x hx => by simpa using hb x hx⟩

theorem rule_covered {p : Option Policy} (h : Covered p) (n : Nat) : ∃ r, rule p n = some r := by
  obtain ⟨q, rfl, r, hr, hs⟩ := h
  simp only [rule, Option.bind_some]
  cases hf : q.errors.find? (·.takes n) with
  | some x => exact ⟨x, rfl⟩
  | none =>
    have := List.find?_eq_none.mp hf r hr
    simp [Rule.takes, hs] at this

/-! ## An answer of a failed route -/

/-- Once a provider was asked, the client reads the operator's answer and nothing else. -/
theorem failed_covered {c : Call} (h : Covered c.policy) (f : Failure) (unsure : Bool) (status : Nat) (body : Json) :
    ∃ r, Written c.policy r ∧ failed c (some f) unsure status body = (r.status, r.body) := by
  obtain ⟨r, hr⟩ := rule_covered h f.status
  exact ⟨r, (rule_written hr).1, by simp [failed, hr]⟩

/-- Two failures of one status are one failure to the client. -/
theorem failed_same {c : Call} (h : Covered c.policy) {f g : Failure} (e : f.status = g.status) (u u' : Bool)
    (s s' : Nat) (b b' : Json) : failed c (some f) u s b = failed c (some g) u' s' b' := by
  obtain ⟨r, hr⟩ := rule_covered h f.status
  simp [failed, hr, ← e]

/-- The body of a provider's error answer does not change the status it is matched by. -/
theorem status_only (c : Call) (read : String → Option Json) (n : Nat) (b b' : String) :
    (attempt c read n (.status b)).status = (attempt c read n (.status b')).status := by
  simp [attempt, told]

/-- A client cannot tell two error bodies of one status apart. -/
theorem body_unread {c : Call} (h : Covered c.policy) (read : String → Option Json) (n : Nat) (b b' : String)
    (u u' : Bool) (s s' : Nat) (j j' : Json) :
    failed c (some (attempt c read n (.status b))) u s j = failed c (some (attempt c read n (.status b'))) u' s' j' :=
  failed_same h (status_only c read n b b') u u' s s' j j'

theorem failureStatus_error (a b : Nat) : 400 ≤ failureStatus a b ∧ failureStatus a b ≤ 599 := by
  simp only [failureStatus, errorStatus, decide_eq_true_eq]
  split
  · assumption
  · split
    · assumption
    · omega

/-- Every failure is matched by an error status. -/
theorem attempt_error (c : Call) (read : String → Option Json) (n : Nat) (f : Fault) :
    400 ≤ (attempt c read n f).status ∧ (attempt c read n f).status ≤ 599 := by
  cases f <;> simp only [attempt, told] <;> (try exact failureStatus_error _ _)
  split
  · simp
  · exact failureStatus_error _ _

/-- The class the router goes by, and whether the deployment's health counts it, are those of the
answer's status. -/
theorem attempt_class (c : Call) (read : String → Option Json) (n : Nat) (b : String) :
    (attempt c read n (.status b)).cls = classify n b ∧
      (attempt c read n (.status b)).counts = some (healthFailure n (classify n b)) ∧
      (attempt c read n (.status b)).seen = n ∧ (attempt c read n (.status b)).code = "" := by
  simp [attempt, told]

/-- Only a client that left tells nothing of the deployment: any other failure counts against its health
or does not. -/
theorem attempt_counts (c : Call) (read : String → Option Json) (n : Nat) (f : Fault) :
    (attempt c read n f).counts = none ↔ f = .gone := by
  cases f <;> simp only [attempt, told]
  case core => split <;> simp
  all_goals simp

/-- What a name is made of. -/
def InName (c : Char) : Prop := c.isAlphanum = true ∨ c ∈ ['_', '-', '.', '/']

theorem asName_inName (s : String) : ∀ c ∈ (asName s).toList, InName c := by
  intro c hc
  unfold asName at hc
  split at hc
  · next h =>
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 c hc
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact .inl h
    · have h : c ∈ ['_', '-', '.'] := by simpa using h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> simp [InName, h]
  · simp at hc

theorem twoNames_inName {a b : String} (ha : ∀ c ∈ a.toList, InName c) (hb : ∀ c ∈ b.toList, InName c) :
    ∀ c ∈ (twoNames a b).toList, InName c := by
  intro c hc
  unfold twoNames at hc
  split at hc
  · exact ha c hc
  split at hc
  · exact hb c hc
  · simp only [String.toList_append, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact ha c hc
    · have hc : c = '/' := by simpa using hc
      simp [InName, hc]
    · exact hb c hc

theorem providerNames_inName (r : Redact) (body : Option Json) : ∀ c ∈ (providerNames r body).toList, InName c := by
  unfold providerNames
  exact twoNames_inName (asName_inName _) (asName_inName _)

theorem none_inName : ∀ c ∈ ("" : String).toList, InName c := by simp

/-- What the log says a provider called its error is a name: no text of a request it quotes gets there. -/
theorem attempt_named (c : Call) (read : String → Option Json) (n : Nat) (f : Fault) :
    ∀ ch ∈ (attempt c read n f).named.toList, InName ch := by
  have h : (attempt c read n f).named = errorName c read f := rfl
  rw [h]
  cases f with
  | status b => exact providerNames_inName _ _
  | inside e => exact providerNames_inName _ _
  | core e =>
    simp only [errorName]
    split
    · exact providerNames_inName _ _
    · exact none_inName
  | _ => exact none_inName

/-- An error answer as the one event of a stream. -/
def framed (body : String) : String := "data: " ++ body ++ "\n\n"

theorem errorJson_framed (read : String → Option Json) (body : String) (j : Json) (h : read body = some j)
    (line : ∀ c ∈ body.toList, c ≠ '\n' ∧ c ≠ '\r') (none : read (framed body) = none) :
    errorJson read (framed body) = errorJson read body := by
  have keep : ∀ l : List Char, (∀ c ∈ l, c ≠ '\n' ∧ c ≠ '\r') →
      (l ++ ['\n', '\n']).takeWhile (fun c => c != '\n' && c != '\r') = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons c l ih =>
      have hc := hl c (List.mem_cons_self ..)
      rw [List.cons_append, List.takeWhile_cons, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
      simp [hc.1, hc.2]
  have cut : firstData true (framed body).toList = some body.toList := by
    have : (framed body).toList = 'd' :: 'a' :: 't' :: 'a' :: ':' :: ' ' :: (body.toList ++ ['\n', '\n']) := by
      simp [framed, String.toList_append]
    rw [this, firstData, keep _ line]
  unfold errorJson
  rw [none, cut, h]
  simp [h]

/-- A provider's error that comes as an event of the stream a client asked for is told, and named in the
log, as the same error plain. -/
theorem attempt_framed (c : Call) (read : String → Option Json) (n : Nat) (body : String) (j : Json)
    (h : read body = some j) (line : ∀ ch ∈ body.toList, ch ≠ '\n' ∧ ch ≠ '\r') (none : read (framed body) = none) :
    (attempt c read n (.status (framed body))).message = (attempt c read n (.status body)).message ∧
      (attempt c read n (.status (framed body))).named = (attempt c read n (.status body)).named := by
  have e := errorJson_framed read body j h line none
  constructor <;> simp only [attempt, told, errorName, e]

/-- And no client reads it. -/
theorem named_unread (c : Call) (f : Failure) (s : String) (u : Bool) (status : Nat) (body : Json) :
    failed c (some { f with named := s }) u status body = failed c (some f) u status body := rfl

/-- A client that is told nothing (`quiet`) reads one message for every failure. -/
theorem quiet_message {c : Call} (h : c.quiet = true) (read : String → Option Json) (n : Nat) (f : Fault) :
    (attempt c read n f).message = genericMessage 502 := by
  cases f <;> simp only [attempt, told, h, ite_true]
  split <;> rfl

/-! ## The last event of a stream -/

/-- The operator's answer as a stream's last event, or the gateway's own error. -/
theorem stop_covered {c : Call} (h : Covered c.policy) (seq : Nat) (origin code message : String) :
    ∃ r, Written c.policy r ∧ stopEvent c seq origin code message = ruleEvent c.kind seq r := by
  obtain ⟨r, hr⟩ := rule_covered h 502
  exact ⟨r, (rule_written hr).1, by simp [stopEvent, hr]⟩

/-- An error event of the provider reaches the client as the operator's answer. -/
theorem event_covered {c : Call} (h : Covered c.policy) {read : String → Option Json} {t t' : Told} {ev : String}
    {ps : List Piece} (he : event c read t ev = (t', .failure ps)) :
    ∃ r n, Written c.policy r ∧ ps = [.text (ruleEvent c.kind n r)] := by
  have hn : ∀ n, rule c.policy n ≠ none := fun n h' => by
    obtain ⟨r, hr⟩ := rule_covered h n
    simp [hr] at h'
  simp only [event] at he
  repeat' split at he
  all_goals simp only [Prod.mk.injEq, Shown.failure.injEq, reduceCtorEq, and_false] at he
  · next r hr => exact ⟨r, _, (rule_written hr).1, he.2.symm⟩
  · exact absurd (by assumption) (hn _)

/-! ## A whole answer -/

/-- Only an answer of status 200 the edge has written is shown: any other status is a failure. -/
theorem whole_shown {c : Call} {read : String → Option Json} {t : Translate} {passes keeps : Bool}
    {keep : Option Keep} {answered : Nat} {body : String} {status : Nat} {ps : List Piece} {saved : Option Saved}
    (h : whole c read t passes keeps keep answered body = .shown status ps saved) :
    answered = 200 ∧ ∃ text, Impl.Edge.answer c read text = some ps := by
  simp only [whole] at h
  split at h
  · simp at h
  · next ha =>
    refine ⟨Decidable.not_not.mp ha, ?_⟩
    repeat' split at h
    all_goals first
      | (simp only [Whole.shown.injEq] at h; obtain ⟨_, rfl, _⟩ := h; exact ⟨_, by assumption⟩)
      | simp at h

/-- What is shown of an answer is the view's document, unless nothing of it is to be changed. -/
theorem answer_framed {c : Call} {read : String → Option Json} {text : String} {ps : List Piece}
    (hc : c.plain = false) (h : Impl.Edge.answer c read text = some ps) :
    ∃ ms d, (read text).bind members = some ms ∧ frame c (c.view false) [] false ms = some d ∧ ps = print "" d "" := by
  simp only [Impl.Edge.answer, hc, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨ms, hm, d, hd, rfl⟩ := h
  obtain ⟨j, hj, hm⟩ := hm
  exact ⟨ms, d, by simp [hj, hm], hd, rfl⟩

end Edge.Failure
