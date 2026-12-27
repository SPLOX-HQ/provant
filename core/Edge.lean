import Edge.View
import Edge.Turn
import Edge.Stream
import Edge.Policy
import Edge.Send
import Edge.Scrub
import Edge.Keep
import Edge.Access
import Edge.Seals
/-
Edge.correct: what the public edge of the gateway keeps, stated of the functions the program runs
(Impl/Edge/*). `Covered`: the operator has an answer for every failure of a provider.
-/
namespace Edge
open Spec Spec.Edge Impl.Edge
open Edge.Failure (Covered Written)

structure Correct : Prop where
  -- Failures
  /-- Once a provider was asked, a failed request is answered by the operator's own text. -/
  failure : ∀ (c : Call), Covered c.policy → ∀ f unsure status body,
    ∃ r, Written c.policy r ∧ failed c (some f) unsure status body = (r.status, r.body)
  /-- The body of a provider's error answer changes nothing of what the client reads. -/
  unread : ∀ (c : Call), Covered c.policy → ∀ read n b b' u u' s s' j j',
    failed c (some (attempt c read n (.status b))) u s j = failed c (some (attempt c read n (.status b'))) u' s' j'
  /-- The class of a provider's error answer, and whether health counts it. -/
  classed : ∀ c read n b, (attempt c read n (.status b)).cls = classify n b ∧
    (attempt c read n (.status b)).counts = some (healthFailure n (classify n b)) ∧
    (attempt c read n (.status b)).seen = n ∧ (attempt c read n (.status b)).code = ""
  /-- What the provider called its error is for the log: a name, never a text of a request, and nothing
  of what a client reads goes by it. -/
  named : (∀ c read n f, ∀ ch ∈ (attempt c read n f).named.toList, Edge.Failure.InName ch) ∧
    ∀ c f s unsure status body,
      failed c (some { f with named := s }) unsure status body = failed c (some f) unsure status body
  /-- A provider's error that comes as an event of the stream is told, and named in the log, as the same
  error plain. -/
  framed : ∀ c read n body j, read body = some j → (∀ ch ∈ body.toList, ch ≠ '\n' ∧ ch ≠ '\r') →
    read (Edge.Failure.framed body) = none →
    (attempt c read n (.status (Edge.Failure.framed body))).message = (attempt c read n (.status body)).message ∧
      (attempt c read n (.status (Edge.Failure.framed body))).named = (attempt c read n (.status body)).named
  /-- A client that is to be told nothing reads one message. -/
  quiet : ∀ c read n f, c.quiet = true → (attempt c read n f).message = genericMessage 502
  /-- An error event of a provider is shown as the operator's own text. -/
  errorEvent : ∀ (c : Call), Covered c.policy → ∀ read t t' ev ps, event c read t ev = (t', .failure ps) →
    ∃ r n, Written c.policy r ∧ ps = [.text (ruleEvent c.kind n r)]
  /-- An answer of an error status is never shown, and what is shown the edge has written. -/
  whole : ∀ c read t passes keeps keep answered body status ps saved,
    whole c read t passes keeps keep answered body = .shown status ps saved →
      answered = 200 ∧ ∃ text, Impl.Edge.answer c read text = some ps
  -- Streams, for any provider, any session of the core and any reader
  /-- Each piece written is of an event the edge has shown, or the operator's or the gateway's own
  text; nothing is written before the first content; a stream handed back to the router gave the
  client nothing. -/
  stream : ∀ {σ : Type} (x : Session σ) c read v, Stream.Lives x c read v → Stream.Good c read v.pub
  /-- The answer's closing event waits for its charge. -/
  closing : ∀ {σ : Type} (x : Session σ) c read v, Stream.Lives x c read v →
    (∀ b, ∀ p ∈ (Live.bytes x read v b).pub.out, Stream.Early c read p) ∧
    (∀ cause, ∀ p ∈ (Live.finish x read cause v).pub.out, Stream.Early c read p)
  /-- And an answer that could not be charged never gets it. -/
  uncharged : ∀ {σ : Type} (x : Session σ) c read v, Stream.Lives x c read v →
    ∀ p ∈ (Live.settled .failed v).pub.out, ∃ o k m, p = .text (Impl.Edge.errorEvent c.kind o k m)
  /-- A stream is complete only with its closing event, and never when its connection broke. -/
  complete : (∀ s : Impl.Edge.Stream, s.complete = true → s.over = some .clean) ∧
    ∀ {σ : Type} (x : Session σ) read v f, v.pub.done = false →
      (Live.finish x read (some f) v).pub.complete = false
  /-- A client that left before its answer began is no failure of the deployment, and only that tells
  nothing of its health. -/
  left : (∀ c read n f, (attempt c read n f).counts = none ↔ f = .gone) ∧
    ∀ {σ : Type} (x : Session σ) read v, v.pub.done = false → v.pub.started = false →
      ∃ f, (Live.finish x read (some .gone) v).pub.lost = some f ∧ f.counts = none
  /-- What the core has given up is not shown further. -/
  givenUp : ∀ (s : Impl.Edge.Stream) read r ev, r.error ≠ none →
    (s.translated read r).done = true ∧ (s.passed read r ev).done = true
  /-- An ended stream is silent. -/
  ended : ∀ {σ : Type} (x : Session σ) read v, v.pub.done = true → ∀ b cause,
    (Live.bytes x read v b).pub.out = #[] ∧ (Live.finish x read cause v).pub.out = #[]
  /-- The provider's last event ends the stream: the host waits for nothing after it, and nothing after it
  is read. While the connection is open, no other event ends an answer as a whole one. -/
  last : ∀ {σ : Type} (x : Session σ) read v b,
    ((Live.fed x read v b).whole x = true → (Live.bytes x read v b).pub.done = true) ∧
    (v.pub.done = false → (Live.bytes x read v b).pub.over = some .clean → (Live.fed x read v b).whole x = true) ∧
    (∀ ev, v.whole x = true → Live.one x read v ev = v)
  /-- The session is the proved core's, and so is the translation of a whole answer. An answer is whole
  only with the end the core has read, in a protocol that has one. -/
  core : ∀ st b clean, session.feed st b = fed (Impl.run (.streamFeed st b)) ∧
    session.finish st clean = fed (Impl.run (.streamFinish st (if clean then .clean else .cut))) ∧
    (session.whole st = true → st.finished = true ∧ lastWord st.setup.profile.module = true)
  translate : ∀ h p request stamp state responses answer,
    (translate h p request stamp state responses).chat answer =
      replyOf (Impl.run (.replyRoutedH h p request stamp (.body answer) state)) ∧
    ∀ f r, (translate h p request stamp state responses).responses = some f →
      f r = replyOf (Impl.run (.responsesReply ⟨r.1, [], r.2⟩))
  -- A conversation the gateway keeps
  /-- Its client reads none of the model's private state. -/
  kept : ∀ j, Turn.Clean (strip j)
  /-- A turn is stored only of an answer that came whole, and only with seals of its own account. -/
  saved : ∀ (s : Impl.Edge.Stream) t, s.saved = some t → s.over = some .clean
  owned : ∀ k block ms t, save k block ms = some (some t) → k.id ≠ "" ∧
    (∃ p is, within "provant" ms = some p ∧ get "parts" p = some (.arr is) ∧ sealedFor k is.toList = true) ∧
    (k.replay = true → t.answer = ms.filter (·.1 ≠ "provant") ∧ t.block = block ∧ block ≠ none) ∧
    (k.replay = false → t.answer = ms ∧ t.block = none)
  /-- What is accepted of its requests, what is sent of it, and where to (Edge/Keep.lean). -/
  keep : Keep.Correct
  /-- Which callers authorized outside the gateway come in, and as whom (Edge/Access.lean). -/
  access : Access.Correct
  /-- A caller authorized outside the gateway reads who made an answer only sealed, and brings back only
  what a seal opens to (Edge/Seals.lean). -/
  seals : Seals.Correct
  -- Views
  /-- A member the view does not keep is not shown, in an answer, in an event, nor in the answer an
  event carries. -/
  view : ∀ c v ids ev ms d, frame c v ids ev ms = some d → ∃ ds, d = .obj ds ∧ ∀ {k y}, (k, y) ∈ ds →
    v.fields.keeps (if ev then eventKeys else frameKeys) k = true ∧
    ∃ x, (k, x) ∈ ms ∧
      ((k ≠ "response" ∧ (if ev then member else stated) c v (approvals ms ++ ids) k x = some y) ∨
       (k = "response" ∧ ∃ r rs, members x = some r ∧ y = .obj rs ∧
          View.Shows c v (approvals ms ++ ids) frameKeys r rs) ∨
       (k = "response" ∧ x = .null ∧ y = .json .null))
  /-- Nor is one that is hidden from the items, their parts or the usage. Beside the content a client reads
  numbers, truth values, words of the protocol and its own request, whatever the provider wrote there
  (Edge/View.lean). -/
  inside : ∀ c v ids, View.Inside c v ids
  /-- What a client reads of an error's text (Edge/Scrub.lean). -/
  scrub : Scrub.Correct redact scrubText leaky genericMessage scrubMessage scrubValue publicLiteral shapeError
    cleanEventError classify healthFailure providerMessage coreFailure inBandFailure failMessage
  /-- Names of the gateway stand for the provider's. -/
  names : ∀ c v ids x, (v.model = true → member c v ids "model" x = some (.json (.str c.route))) ∧
    (v.id = true → member c v ids "id" x = some (.json (.str c.id)))
  itemNames : ∀ c v type x d, v.itemIds = true → itemMember c v type "id" x = some d →
    d = .json (.str (alias c.request (x.str?.getD ""))) ∨ d = .seal .handle approvalHead approvalHead (x.str?.getD "")
  /-- The content, and what ties a call to its result, are never changed. -/
  content : ∀ c v ids x, ∀ k ∈ View.untouched, member c v ids k x = some (.json x)
  /-- What is shown of an event has the kinds of value the protocol gives them. -/
  kinds : ∀ c v ids ms ds, frame c v ids true ms = some (.obj ds) → ∀ {k y}, k ∈ "type" :: numbers ++ textKeys → (k, y) ∈ ds →
    ∃ x, (k, x) ∈ ms ∧ y = .json x ∧ fits k x = true
  /-- The reasoning of a provider that keeps no state is shown only sealed. -/
  reasoning : ∀ c v x ms ds, c.native = true → members x = some ms → getStr "type" ms = "reasoning" →
    item c v x = some (.obj ds) → ∀ {d}, ("encrypted_content", d) ∈ ds → ∃ aad plain, d = .seal .native nativeHead aad plain
  /-- What is written around a sealed value does not depend on it. -/
  sealed : ∀ before after d, (print before d after).map View.bareP = print before (View.bare d) after
  -- The operator's file
  /-- A file loads only if the policy of every route is sound. -/
  policy : ∀ r external routes hooks ps, policies r external routes hooks = .ok ps →
    ps.map (·.1) = routes ∧ ∀ x ∈ ps, Policy.Sound r external x.2
  -- Requests
  /-- What of a request may reach a provider (Edge/Request.lean). -/
  request : Request.Correct nativeSlots nativePrepare routeSlots routeOpen reservedField singleCandidate identityOf
    applyEdits passBody
  /-- A target is sent the model the core names, and no provider the client named. -/
  sent : ∀ a read native raw opened path b, Ask.passed a read native raw opened = .request path b →
    ∃ out, b = object out ∧ Request.Distinct out ∧ get "provider" out = none ∧ ∃ model, get "model" out = some (.str model)
  /-- A translated request is the core's, but for the options the edits name. -/
  translated : ∀ (a : Ask) request path b, a.translated request = .request path b →
    ∃ r, Impl.EndpointPolicy.attach a.pin (Impl.run (.chatRoutedH a.handle a.profile request)) = .request r ∧
      path = r.path ∧ (b = r.body ∨ ∃ ms out, members r.body = some ms ∧ b = object out ∧ Request.Distinct out ∧
        ∀ k ∈ Send.fixed, get k out = get k ms)
  /-- A target that needs a chat form refuses a request without one, with the reader's status. -/
  unsupported : ∀ e, (Impl.Edge.unsupported e).1 = e.1
  /-- Only a request without a chat form has a view for the router alone. -/
  read : ∀ read raw, (readResponses read raw).portable = portable raw ∧
    ((readResponses read raw).view ≠ none → ∃ e, (readResponses read raw).chat = .error e)
  /-- No edit changes the model, the messages, the tools, the stream or the limit. -/
  edits : ∀ (a : Ask) path path' ms b, Request.Distinct ms → a.finish path (object ms) = .request path' b →
    path' = path ∧ ∃ out, b = object out ∧ Request.Distinct out ∧ ∀ k ∈ Send.fixed, get k out = get k ms
  /-- The gateway's sealed state of a conversation is not sent to a provider. -/
  blocks : ∀ (a : Ask) read xs, ∀ x ∈ a.carried read xs, isBlock x = false
  /-- A caller authorized elsewhere names no member that only the gateway sets. -/
  caller : ∀ ms, caller ms = none → singleCandidate ms = true ∧ reservedField ms = false
  hints : ∀ read raw, ∀ m ∈ (readResponses read raw).hints,
    m.1 ∈ ["prompt_cache_retention", "prompt_cache_key"] ∧ m ∈ raw
  way : ∀ kind d p kept readable carried own, wayOf kind d p kept readable carried own = .native ↔
    kind = .responses ∧ kept = false ∧ d = .responses ∧ own = true

theorem correct : Correct where
  failure _ h := Failure.failed_covered h
  unread _ h := Failure.body_unread h
  classed := Failure.attempt_class
  named := ⟨Failure.attempt_named, Failure.named_unread⟩
  framed := Failure.attempt_framed
  quiet _ read n f h := Failure.quiet_message h read n f
  errorEvent _ h _ _ _ _ _ he := Failure.event_covered h he
  whole _ _ _ _ _ _ _ _ _ _ _ h := Failure.whole_shown h
  stream _ _ _ _ h := Stream.lives_good h
  closing _ _ _ _ h := Stream.lives_early h
  uncharged _ _ _ _ h := (Stream.uncharged h).2
  complete := ⟨fun _ => Stream.complete_clean, fun _ _ _ f hd => Stream.torn_incomplete hd f⟩
  left := ⟨Failure.attempt_counts, fun _ _ _ hd hs => Stream.left hd hs⟩
  givenUp _ _ _ ev h := Stream.given_up h ev
  ended _ _ _ h := Stream.done_silent h
  last _ _ _ _ := ⟨Stream.whole_over, Stream.clean_whole, fun ev h => Stream.whole_read h ev⟩
  core _ _ _ := ⟨rfl, rfl, fun h => by simpa [session] using h⟩
  translate _ _ _ _ _ responses _ := ⟨rfl, fun f r h => by
    cases responses <;> simp only [Impl.Edge.translate, ite_true, Bool.false_eq_true, ite_false, reduceCtorEq,
      Option.some.injEq] at h
    rw [← h]⟩
  kept := Turn.strip_clean
  saved _ _ h := Turn.saved_whole h
  owned _ _ _ _ h := Turn.save_sealed h
  keep := Keep.correct
  access := Access.correct
  seals := Seals.correct
  view _ _ _ _ _ _ h := View.frame_shows h
  inside := View.inside
  scrub := Scrub.correct
  names c v ids x := ⟨View.member_model c v ids x, fun h => (View.member_id c v ids x h).1⟩
  itemNames _ _ _ _ _ hv h := View.item_id hv h
  content c v ids x k h := View.member_untouched c v ids x k h
  kinds _ _ _ _ _ h _ _ hk hd := View.frame_fits h hk hd
  reasoning _ _ _ _ _ hn hm ht h _ hd := View.native_sealed hn hm ht h hd
  sealed := View.print_bare
  policy _ _ _ _ _ h := Policy.policies_sound h
  request := Request.correct
  sent _ _ _ _ _ _ _ h := Send.passed_named h
  translated _ _ _ _ h := Send.translated_core h
  unsupported _ := rfl
  read := Send.read_view
  edits _ _ _ _ _ hd h := Send.finish_fixed hd h
  blocks := Send.carried_blockless
  caller _ h := Send.caller_free h
  hints := Send.hints_named
  way := Send.way_native

end Edge
