import Edge.Failure
/-
Edge.Stream: everything a client reads of a stream, for any provider, any session of the core and
any reader (Impl/Edge/Stream.lean, the functions that run). Each piece the host is given to write is
an event as `event` shows it, or a text of the operator's or of the gateway's own. The provider's
bytes have no other way to the client.
-/
namespace Edge.Stream
open Spec Spec.Edge Impl.Edge

/-- A piece a client may be given before the charge is known. -/
inductive Early (c : Call) (read : String → Option Json) : Piece → Prop where
  /-- Of an event of the answer, which is not its closing one. -/
  | event {t t' ev ps p} : event c read t ev = (t', .event ps false) → p ∈ ps → Early c read p
  /-- Of the provider's error event, as the edge shows it. -/
  | failure {t t' ev ps p} : event c read t ev = (t', .failure ps) → p ∈ ps → Early c read p
  /-- The operator's answer to a failure after content, or the gateway's own error. -/
  | stop {seq origin code message} : Early c read (.text (stopEvent c seq origin code message))
  | own {origin code message} : Early c read (.text (errorEvent c.kind origin code message))

/-- A piece of the closing events: written once the charge is booked. -/
def Late (c : Call) (read : String → Option Json) (p : Piece) : Prop :=
  ∃ t t' ev ps last, event c read t ev = (t', .event ps last) ∧ p ∈ ps

/-- What holds of a stream at every moment. -/
structure Good (c : Call) (read : String → Option Json) (s : Stream) : Prop where
  call : s.call = c
  out : ∀ p ∈ s.out, Early c read p ∨ (s.over = some .clean ∧ Late c read p)
  pending : ∀ p ∈ s.pending, Early c read p
  last : ∀ p ∈ s.last, Late c read p
  /-- Before the first content nothing is written. -/
  silent : s.started = false → s.out = #[]
  /-- A stream the router may go on from gave the client nothing. -/
  lost : s.lost.isSome → s.started = false ∧ s.over = none ∧ s.last = []
  /-- The closing event waits for the charge. -/
  waits : s.last ≠ [] → s.over = some .clean

variable {c : Call} {read : String → Option Json} {s : Stream}

/-- What is true while a step runs: nothing written before content, and no closing event written. -/
structure Mid (c : Call) (read : String → Option Json) (s : Stream) : Prop where
  call : s.call = c
  out : ∀ p ∈ s.out, Early c read p
  pending : ∀ p ∈ s.pending, Early c read p
  last : ∀ p ∈ s.last, Late c read p
  silent : s.started = false → s.out = #[]
  lost : s.lost.isSome → s.started = false ∧ s.over = none ∧ s.last = []
  waits : s.last ≠ [] → s.over = some .clean

theorem Mid.good (h : Mid c read s) : Good c read s :=
  ⟨h.call, fun p hp => .inl (h.out p hp), h.pending, h.last, h.silent, h.lost, h.waits⟩

theorem off {b : Bool} (h : ¬b = true) : b = false := by simpa using h

theorem not_done (h : s.done = false) : s.over = none ∧ s.lost = none := by
  simpa [Impl.Edge.Stream.done] using h

theorem Mid.open_ (h : Mid c read s) (hd : s.done = false) : s.last = [] := by
  by_cases hl : s.last = []
  · exact hl
  · have := h.waits hl
    simp [(not_done hd).1] at this

theorem lose_mid (h : Mid c read s) (hd : s.done = false) (hs : s.started = false) (f : Fault) :
    Mid c read (s.lose read f) where
  call := h.call
  out := h.out
  pending := by simp [Stream.lose]
  last := h.last
  silent := h.silent
  lost _ := ⟨hs, (not_done hd).1, h.open_ hd⟩
  waits := h.waits

theorem begin_mid (h : Mid c read s) (hd : s.done = false) : Mid c read s.begin_ where
  call := h.call
  out p hp := by
    simp only [Stream.begin_, Array.mem_append] at hp
    exact hp.elim (h.out p) (h.pending p)
  pending := by simp [Stream.begin_]
  last := h.last
  silent hs := by simp [Stream.begin_] at hs
  lost hl := by simp [Stream.begin_, (not_done hd).2] at hl
  waits := h.waits

theorem stop_mid (h : Mid c read s) (hd : s.done = false) (why : End) {ps : List Piece}
    (hp : ∀ p ∈ ps, Early c read p) : Mid c read (s.stop why ps) where
  call := h.call
  out p hm := by
    simp only [Stream.stop, Array.mem_append, List.mem_toArray] at hm
    exact hm.elim (h.out p) (hp p)
  pending := by simp [Stream.stop]
  last := h.last
  silent hs := by simp [Stream.stop] at hs
  lost hl := by simp [Stream.stop, (not_done hd).2] at hl
  waits hl := absurd (h.open_ hd) hl

theorem early_stop (h : Mid c read s) (seq : Nat) (origin code message : String) :
    ∀ p ∈ [Piece.text (stopEvent s.call seq origin code message)], Early c read p := by
  intro p hp
  rw [h.call] at hp
  simp only [List.mem_singleton] at hp
  exact hp ▸ .stop

theorem refuse_mid (h : Mid c read s) (hd : s.done = false) : Mid c read (s.refuse read) := by
  simp only [Stream.refuse]
  split
  · exact stop_mid h hd _ (early_stop h _ _ _ _)
  · next hs => exact lose_mid h hd (off hs) _

theorem contradict_mid (h : Mid c read s) (hd : s.done = false) : Mid c read (s.contradict read) := by
  simp only [Stream.contradict]
  split
  · exact stop_mid h hd _ (early_stop h _ _ _ _)
  · next hs => exact lose_mid h hd (off hs) _

theorem interrupt_mid (h : Mid c read s) (hd : s.done = false) (f : Option Fault) :
    Mid c read (s.interrupt read f) := by
  simp only [Stream.interrupt]
  split
  · exact stop_mid h hd _ (early_stop h _ _ _ _)
  · next hs => exact lose_mid h hd (off hs) _

theorem overflow_mid (h : Mid c read s) (hd : s.done = false) : Mid c read s.overflow := by
  simp only [Stream.overflow]
  refine stop_mid (begin_mid h hd) (by simpa [Impl.Edge.Stream.done, Impl.Edge.Stream.begin_] using hd) _ ?_
  intro p hp
  simp only [List.mem_singleton] at hp
  rw [hp, h.call]
  exact .own

theorem hold_mid (h : Mid c read s) (hd : s.done = false) (ev : String) : Mid c read (s.hold read ev) := by
  simp only [Stream.hold]
  split
  · exact ⟨h.call, h.out, h.pending, h.last, h.silent, h.lost, h.waits⟩
  · split
    · exact contradict_mid h hd
    · exact h

theorem kept_same {s' : Stream} {ev : String} {e : Option String} (h : s.kept read ev = some (s', e)) :
    ∃ t, s' = { s with turn := t } := by
  simp only [Stream.kept] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact ⟨s.turn, h.1.symm⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, h, _⟩ := h
    exact ⟨_, h.symm⟩

theorem turn_mid (h : Mid c read s) (t : Option (Keep × Impl.Edge.Turn)) : Mid c read { s with turn := t } :=
  ⟨h.call, h.out, h.pending, h.last, h.silent, h.lost, h.waits⟩

theorem told_mid (h : Mid c read s) (t : Told) : Mid c read { s with told := t } :=
  ⟨h.call, h.out, h.pending, h.last, h.silent, h.lost, h.waits⟩

theorem take_mid (h : Mid c read s) (content : Bool) (error : Option Members) (ev : String) :
    Mid c read (s.take read content error ev) := by
  simp only [Stream.take]
  split
  · exact h
  · next hd =>
    have hd : s.done = false := by simpa using hd
    split
    · exact contradict_mid h hd
    · next hk => obtain ⟨t, rfl⟩ := kept_same hk; exact turn_mid h t
    · next s' ev' hk =>
      obtain ⟨t, rfl⟩ := kept_same hk
      have h := turn_mid h t
      have hd : ({ s with turn := t } : Stream).done = false := hd
      generalize ({ s with turn := t } : Stream) = s at h hd
      have hc := h.call
      cases he : Impl.Edge.event s.call read s.told ev' with
      | mk told shown =>
        have h' := told_mid h told
        have hd' : ({ s with told } : Stream).done = false := hd
        cases shown with
        | nothing => exact h'
        | refused => exact refuse_mid h' hd'
        | failure ps =>
          simp only
          split
          · refine stop_mid h' hd' _ fun p hp => ?_
            rw [hc] at he
            exact .failure he hp
          · next hs => exact lose_mid h' hd' (off hs) _
        | event ps last =>
          simp only
          split
          · exact hold_mid (told_mid h { told with next := s.told.next }) hd _
          · next hl =>
            have hl : last = false := by
              simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hl
              exact hl.1
            subst hl
            have h2 : Mid c read { s with told, pending := s.pending ++ ps.toArray, waiting := s.waiting + Stream.sizeOf ps } := {
              call := h.call, out := h.out, last := h.last, silent := h.silent, lost := h.lost, waits := h.waits
              pending := fun p hp => by
                simp only [Array.mem_append, List.mem_toArray] at hp
                rw [hc] at he
                exact hp.elim (h.pending p) (.event he) }
            split
            · exact begin_mid h2 hd
            · exact h2

theorem measure_mid (h : Mid c read s) (n : Nat) : Mid c read (s.measure n) := by
  simp only [Stream.measure]
  split
  · next hd =>
    refine overflow_mid h ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
    exact hd.1.1
  · exact h

theorem events_mid (h : Mid c read s) (content : Bool) (error : Option Members) (evs : List String) :
    Mid c read (evs.foldl (fun s ev => s.take read content error ev) s) := by
  induction evs generalizing s with
  | nil => exact h
  | cons ev t ih => exact ih (take_mid h content error ev)

/-- One piece of the session, cut into its events. -/
theorem piece_mid (h : Mid c read s) (p : String) :
    Mid c read (if s.done then s else if Stream.contradicts read p then s.contradict read
      else (Stream.events p).foldl (fun s ev => s.take read true none ev) s) := by
  split
  · exact h
  · next hd =>
    split
    · exact contradict_mid h (by simpa using hd)
    · exact events_mid h _ _ _

theorem pieces_mid (h : Mid c read s) (ps : List String) :
    Mid c read (ps.foldl (fun s p =>
      if s.done then s else if Stream.contradicts read p then s.contradict read
      else (Stream.events p).foldl (fun s ev => s.take read true none ev) s) s) := by
  induction ps generalizing s with
  | nil => exact h
  | cons p t ih => exact ih (piece_mid h p)

theorem contradict_done : (s.contradict read).done = true := by
  simp only [Stream.contradict]
  split <;> simp [Impl.Edge.Stream.done, Stream.stop, Stream.lose]

/-- A stream the core has given up is at its end. -/
theorem giveUp_done (e : Members) : (s.giveUp read (some e)).done = true := by
  simp only [Stream.giveUp]
  split
  · assumption
  · split
    · exact contradict_done
    · simp [Impl.Edge.Stream.done, Stream.lose]

theorem giveUp_mid (h : Mid c read s) (error : Option Members) : Mid c read (s.giveUp read error) := by
  simp only [Stream.giveUp]
  split
  · split
    · exact h
    · next hd =>
      split
      · exact contradict_mid h (off hd)
      · next hs => exact lose_mid h (off hd) (off hs) _
  · exact h

theorem translated_mid (h : Mid c read s) (r : Fed) : Mid c read (s.translated read r) := by
  simp only [Stream.translated]
  refine giveUp_mid (measure_mid (pieces_mid ?_ _) _) _
  split
  · exact h
  · exact giveUp_mid h _

theorem same_mid {s' : Impl.Edge.Stream} (h : Mid c read s) (h1 : s'.call = s.call) (h2 : s'.out = s.out)
    (h3 : s'.pending = s.pending) (h4 : s'.last = s.last) (h5 : s'.started = s.started) (h6 : s'.lost = s.lost)
    (h7 : s'.over = s.over) : Mid c read s' :=
  ⟨h1.trans h.call, h2 ▸ h.out, h3 ▸ h.pending, h4 ▸ h.last, by rw [h5, h2]; exact h.silent,
    by rw [h6, h5, h7, h4]; exact h.lost, by rw [h4, h7]; exact h.waits⟩

/-! ## The provider's own events -/

theorem passed_mid (h : Mid c read s) (r : Fed) (ev : String) : Mid c read (s.passed read r ev) := by
  simp only [Impl.Edge.Stream.passed]
  split
  · exact h
  · next hd =>
    have hd := off hd
    have key : ∀ s' : Impl.Edge.Stream, Mid c read s' → s'.done = false →
        Mid c read (if r.pieces.any (Stream.contradicts read) then s'.contradict read
          else ((s'.take read (!r.pieces.isEmpty || (s'.cap ≠ 0 && s'.cap < r.forwarded)) r.error ev).measure
            r.forwarded).giveUp read r.error) := by
      intro s' h' hd'
      split
      · exact contradict_mid h' hd'
      · exact giveUp_mid (measure_mid (take_mid h' _ _ _) _) _
    by_cases hk : s.keeps = true
    · simp only [hk, ite_true]
      exact key _ (same_mid h rfl rfl rfl rfl rfl rfl rfl) hd
    · simp only [hk]
      exact key _ h hd

/-- What the core has given up is not shown further, translated or passed on. -/
theorem given_up {r : Fed} (h : r.error ≠ none) (ev : String) :
    (s.translated read r).done = true ∧ (s.passed read r ev).done = true := by
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp h
  constructor
  · simp only [Impl.Edge.Stream.translated, he]
    exact giveUp_done e
  · simp only [Impl.Edge.Stream.passed, he]
    split
    · assumption
    · split
      · exact contradict_done
      · exact giveUp_done e

/-! ## The end -/

theorem closed_late : ∀ {evs : List String} {t : Told} {ps : List Piece},
    Stream.closed c read t evs = some ps → ∀ p ∈ ps, Late c read p
  | [], t, ps, h, p, hp => by simp only [Stream.closed, Option.some.injEq] at h; subst h; simp at hp
  | ev :: r, t, ps, h, p, hp => by
    simp only [Stream.closed] at h
    split at h
    · next t' qs last he =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨rs, hr, rfl⟩ := h
      rcases List.mem_append.mp hp with hp | hp
      · exact ⟨t, t', ev, qs, last, he, hp⟩
      · exact closed_late hr p hp
    · exact closed_late h p hp
    · simp at h

theorem close_mid (h : Mid c read s) (hd : s.done = false) : Mid c read (s.close read) := by
  simp only [Impl.Edge.Stream.close]
  split
  · exact refuse_mid h hd
  · next ps hps =>
    rw [h.call] at hps
    have start : ∀ s' : Impl.Edge.Stream, Mid c read s' → s'.done = false →
        Mid c read { s' with over := some .clean, last := ps, held := #[] } := by
      intro s' h' hd'
      exact { call := h'.call, out := h'.out, pending := h'.pending, last := closed_late hps, silent := h'.silent
              lost := fun hl => by simp [(not_done hd').2] at hl
              waits := fun _ => rfl }
    split
    · exact start _ h hd
    · exact start _ (begin_mid h hd) (by simpa [Impl.Edge.Stream.done, Impl.Edge.Stream.begin_] using hd)

theorem ending_mid (h : Mid c read s) (hd : s.done = false) (r : Fed) (cause : Option Fault) :
    Mid c read (s.ending read r cause) := by
  simp only [Impl.Edge.Stream.ending]
  have key : ∀ s' : Impl.Edge.Stream, Mid c read s' →
      Mid c read (if s'.done then s'
        else if s'.turn.any (fun t => !t.2.done || cause.isSome) then s'.contradict read
        else if s'.held.isEmpty then s'.interrupt read cause
        else s'.close read) := by
    intro s' h'
    split
    · exact h'
    · next hd' =>
      have hd' := off hd'
      split
      · exact contradict_mid h' hd'
      · split
        · exact interrupt_mid h' hd' _
        · exact close_mid h' hd'
  apply key
  split
  · split
    · exact contradict_mid h hd
    · split
      · exact ⟨h.call, h.out, h.pending, h.last, h.silent, h.lost, h.waits⟩
      · exact h
  · split
    · split
      · exact translated_mid h r
      · next hs => exact lose_mid h hd (off hs) _
    · exact translated_mid h r

theorem ended_mid (h : Mid c read s) (r : Fed) (cause : Option Fault) : Mid c read (s.ended read r cause) := by
  simp only [Impl.Edge.Stream.ended]
  split
  · exact h
  · next hd =>
    refine same_mid (s := match cause, s.started with
      | some .gone, false => s.lose read .gone
      | _, _ => s.ending read r cause) ?_ rfl rfl rfl rfl rfl rfl rfl
    split
    · next hs => exact lose_mid h (off hd) hs _
    · exact ending_mid h (off hd) r _

/-! ## The bytes -/

variable {σ : Type} {x : Session σ} {v : Live σ}

theorem rest_pub : (Live.rest x v).pub = v.pub := by
  simp only [Live.rest]
  split <;> rfl

theorem one_mid (h : Mid c read v.pub) (ev : ByteArray) : Mid c read (Live.one x read v ev).pub := by
  simp only [Live.one]
  split
  · exact h
  · dsimp only
    split
    · exact passed_mid h _ _
    · exact translated_mid h _

theorem all_mid (evs : List ByteArray) : ∀ {v : Live σ}, Mid c read v.pub →
    Mid c read (evs.foldl (Live.one x read) v).pub := by
  induction evs with
  | nil => exact fun h => h
  | cons ev t ih => exact fun h => ih (one_mid h ev)

/-- A stream at rest: what it wrote has gone out, nothing is written before content, and the closing
event waits. -/
structure Rest (c : Call) (read : String → Option Json) (s : Impl.Edge.Stream) : Prop where
  call : s.call = c
  pending : ∀ p ∈ s.pending, Early c read p
  last : ∀ p ∈ s.last, Late c read p
  lost : s.lost.isSome → s.started = false ∧ s.over = none ∧ s.last = []
  waits : s.last ≠ [] → s.over = some .clean

theorem Mid.rest (h : Mid c read s) : Rest c read s := ⟨h.call, h.pending, h.last, h.lost, h.waits⟩

theorem Rest.mid (h : Rest c read s) : Mid c read { s with out := #[] } :=
  ⟨h.call, by simp, h.pending, h.last, fun _ => rfl, h.lost, h.waits⟩

theorem fed_mid (h : Rest c read v.pub) (b : ByteArray) : Mid c read (Live.fed x read v b).pub := by
  have h := h.mid
  simp only [Live.fed]
  split
  · exact h
  · next hd =>
    have hd := off hd
    split
    · rw [rest_pub]; exact interrupt_mid h hd _
    · have fold : ∀ (evs : Array ByteArray) (w : Live σ), Mid c read w.pub →
          Mid c read (evs.foldl (Live.one x read) w).pub := by
        intro evs w hw
        rw [← Array.foldl_toList]
        exact all_mid evs.toList hw
      have fold := fold (Stream.split b v.pub.tail v.pub.blank).1 _
        (same_mid (s' := (Live.mk v.core { v.pub with
            out := #[], line := ‹Nat›, tail := .empty, blank := (Stream.split b v.pub.tail v.pub.blank).2.2 }).pub)
          h rfl rfl rfl rfl rfl rfl rfl)
      split
      · rw [rest_pub]
        simp only
        split
        · next hc =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          refine interrupt_mid ?_ hc.1 _
          exact same_mid fold rfl rfl rfl rfl rfl rfl rfl
        · exact same_mid fold rfl rfl rfl rfl rfl rfl rfl
      · rw [rest_pub]
        split
        · exact fold
        · exact one_mid fold _

theorem close_live (h : Mid c read v.pub) (cause : Option Fault) : Mid c read (Live.close x read cause v).pub := by
  simp only [Live.close]
  split
  · exact h
  · have key : ∀ w : Live σ, Mid c read w.pub →
        Mid c read (if w.pub.done then Live.rest x w else
          ⟨(x.finish w.core (if w.pub.passes then !w.pub.held.isEmpty else cause.isNone)).1,
            w.pub.ended read (x.finish w.core (if w.pub.passes then !w.pub.held.isEmpty else cause.isNone)).2 cause⟩).pub := by
      intro w hw
      split
      · rw [rest_pub]; exact hw
      · exact ended_mid hw _ _
    apply key
    split
    · refine one_mid ?_ _
      exact same_mid h rfl rfl rfl rfl rfl rfl rfl
    · exact h

/-- Whatever bytes the provider sends. -/
theorem bytes_mid (h : Rest c read v.pub) (b : ByteArray) : Mid c read (Live.bytes x read v b).pub := by
  simp only [Live.bytes]
  split
  · exact close_live (fed_mid h b) _
  · exact fed_mid h b

/-- However the provider's stream ends. -/
theorem finish_mid (h : Rest c read v.pub) (cause : Option Fault) : Mid c read (Live.finish x read cause v).pub :=
  close_live (v := ⟨v.core, { v.pub with out := #[] }⟩) h.mid cause

/-- Whatever became of the charge. -/
theorem settled_good (h : Rest c read v.pub) (g : Charge) : Good c read (Live.settled g v).pub := by
  have h := h.mid
  simp only [Live.settled, Impl.Edge.Stream.settled]
  split
  · next ho _ =>
    split
    · next hs => exact {
        call := h.call, pending := h.pending, last := by simp, silent := fun hf => absurd (hs.symm.trans hf) (by simp)
        out := fun p hp => .inl (by
          simp only [List.mem_toArray, List.mem_singleton] at hp
          rw [hp, h.call]
          exact .own)
        lost := fun hl => absurd (ho.symm.trans (h.lost hl).2.1) (by simp)
        waits := fun hl => absurd rfl hl }
    · exact {
        call := h.call, pending := h.pending, last := by simp, silent := fun _ => rfl, out := by simp
        lost := fun hl => ⟨(h.lost hl).1, (h.lost hl).2.1, rfl⟩
        waits := fun hl => absurd rfl hl }
  · next ho _ => exact {
      call := h.call, pending := h.pending, last := by simp, silent := fun hf => by simp at hf
      out := fun p hp => .inr ⟨ho, h.last p (by simpa using hp)⟩
      lost := fun hl => absurd (ho.symm.trans (h.lost hl).2.1) (by simp)
      waits := fun hl => absurd rfl hl }
  · exact h.good

theorem Good.rest (h : Good c read s) : Rest c read s := ⟨h.call, h.pending, h.last, h.lost, h.waits⟩

/-! ## A whole life -/

/-- The streams the host can come to, from an opened one, by the lines it may send. -/
inductive Lives (x : Session σ) (c : Call) (read : String → Option Json) : Live σ → Prop where
  | opened {core s} : s.call = c → s.pending = #[] → s.last = [] → s.out = #[] → s.lost = none → Lives x c read ⟨core, s⟩
  | bytes {w : Live σ} (b : ByteArray) : Lives x c read w → Lives x c read (Live.bytes x read w b)
  | finish {w : Live σ} (cause : Option Fault) : Lives x c read w → Lives x c read (Live.finish x read cause w)
  | settled {w : Live σ} (g : Charge) : Lives x c read w → Lives x c read (Live.settled g w)

/-- Everything a client is ever given of a stream is of an event the edge has shown, or the
operator's or the gateway's own text; nothing goes out before the first content, a stream handed back
to the router gave the client nothing, and a closing event waits for its charge. -/
theorem lives_good (h : Lives x c read v) : Good c read v.pub := by
  induction h with
  | opened h1 h2 h3 h4 h5 =>
    exact { call := h1, out := by simp [h4], pending := by simp [h2], last := by simp [h3], silent := fun _ => h4
            lost := fun hl => by simp [h5] at hl
            waits := fun hl => absurd h3 hl }
  | bytes b _ ih => exact (bytes_mid ih.rest b).good
  | finish cause _ ih => exact (finish_mid ih.rest cause).good
  | settled g _ ih => exact settled_good ih.rest g

/-- Before the charge is known, no piece of a closing event goes out. -/
theorem lives_early (h : Lives x c read v) :
    (∀ b, ∀ p ∈ (Live.bytes x read v b).pub.out, Early c read p) ∧
    (∀ cause, ∀ p ∈ (Live.finish x read cause v).pub.out, Early c read p) :=
  ⟨fun b => (bytes_mid (lives_good h).rest b).out, fun cause => (finish_mid (lives_good h).rest cause).out⟩

/-- A stream that ended writes nothing more of the provider's. -/
theorem done_silent (hd : v.pub.done = true) (b : ByteArray) (cause : Option Fault) :
    (Live.bytes x read v b).pub.out = #[] ∧ (Live.finish x read cause v).pub.out = #[] := by
  have hd : ({ v.pub with out := #[] } : Impl.Edge.Stream).done = true := hd
  simp [Live.bytes, Live.fed, Live.whole, Live.finish, Live.close, hd]

/-- A stream whose connection broke is not complete, whatever came before: its charge is not taken for
sure, even when the client has its closing event. -/
theorem torn_incomplete (hd : v.pub.done = false) (f : Fault) :
    (Live.finish x read (some f) v).pub.complete = false := by
  have key : ∀ (s : Impl.Edge.Stream) (r : Fed), s.done = false → (s.ended read r (some f)).complete = false := by
    intro s r h
    simp [Impl.Edge.Stream.ended, Impl.Edge.Stream.complete, h]
  obtain ⟨core, s⟩ := v
  have hd : ({ s with out := #[] } : Impl.Edge.Stream).done = false := hd
  unfold Live.finish Live.close
  simp only [Option.isNone_some, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
  rw [if_neg (by rw [hd]; exact Bool.false_ne_true), if_neg (by rw [hd]; exact Bool.false_ne_true)]
  exact key _ _ hd

/-! ## The provider's last event -/

theorem stop_over (why : End) (ps : List Piece) : (s.stop why ps).over = some why := rfl

theorem refuse_unclean (h : s.over ≠ some .clean) : (s.refuse read).over ≠ some .clean := by
  simp only [Stream.refuse]
  split
  · simp [stop_over]
  · exact h

theorem contradict_unclean (h : s.over ≠ some .clean) : (s.contradict read).over ≠ some .clean := by
  simp only [Stream.contradict]
  split
  · simp [stop_over]
  · exact h

theorem interrupt_unclean (h : s.over ≠ some .clean) (f : Option Fault) : (s.interrupt read f).over ≠ some .clean := by
  simp only [Stream.interrupt]
  split
  · simp [stop_over]
  · exact h

theorem hold_unclean (h : s.over ≠ some .clean) (ev : String) : (s.hold read ev).over ≠ some .clean := by
  simp only [Stream.hold]
  split
  · exact h
  · split
    · exact contradict_unclean h
    · exact h

theorem take_unclean (h : s.over ≠ some .clean) (content : Bool) (error : Option Members) (ev : String) :
    (s.take read content error ev).over ≠ some .clean := by
  simp only [Stream.take]
  split
  · exact h
  · split
    · exact contradict_unclean h
    · next hk => obtain ⟨t, rfl⟩ := kept_same hk; exact h
    · next s' ev' hk =>
      obtain ⟨t, rfl⟩ := kept_same hk
      split
      · exact h
      · exact refuse_unclean (s := { s with turn := t, told := _ }) h
      · split
        · simp [stop_over]
        · exact h
      · split
        · exact hold_unclean (s := { s with turn := t, told := _ }) h _
        · split <;> exact h

theorem measure_unclean (h : s.over ≠ some .clean) (n : Nat) : (s.measure n).over ≠ some .clean := by
  simp only [Stream.measure]
  split
  · simp [Stream.overflow, stop_over]
  · exact h

theorem giveUp_unclean (h : s.over ≠ some .clean) (error : Option Members) : (s.giveUp read error).over ≠ some .clean := by
  simp only [Stream.giveUp]
  split
  · split
    · exact h
    · split
      · exact contradict_unclean h
      · exact h
  · exact h

theorem events_unclean (evs : List String) : ∀ {s : Impl.Edge.Stream}, s.over ≠ some .clean → ∀ (content : Bool)
    (error : Option Members), (evs.foldl (fun s ev => s.take read content error ev) s).over ≠ some .clean := by
  induction evs with
  | nil => exact fun h _ _ => h
  | cons ev t ih => exact fun h content error => ih (take_unclean h content error ev) content error

theorem pieces_unclean (ps : List String) : ∀ {s : Impl.Edge.Stream}, s.over ≠ some .clean →
    (ps.foldl (fun s p =>
      if s.done then s else if Stream.contradicts read p then s.contradict read
      else (Stream.events p).foldl (fun s ev => s.take read true none ev) s) s).over ≠ some .clean := by
  induction ps with
  | nil => exact fun h => h
  | cons p t ih =>
    refine fun h => ih ?_
    dsimp only
    split
    · exact h
    · split
      · exact contradict_unclean h
      · exact events_unclean _ h _ _

theorem translated_unclean (h : s.over ≠ some .clean) (r : Fed) : (s.translated read r).over ≠ some .clean := by
  simp only [Stream.translated]
  refine giveUp_unclean (measure_unclean (pieces_unclean _ ?_) _) _
  split
  · exact h
  · exact giveUp_unclean h _

theorem passed_unclean (h : s.over ≠ some .clean) (r : Fed) (ev : String) : (s.passed read r ev).over ≠ some .clean := by
  simp only [Impl.Edge.Stream.passed]
  split
  · exact h
  · have key : ∀ s' : Impl.Edge.Stream, s'.over ≠ some .clean →
        (if r.pieces.any (Stream.contradicts read) then s'.contradict read
          else ((s'.take read (!r.pieces.isEmpty || (s'.cap ≠ 0 && s'.cap < r.forwarded)) r.error ev).measure
            r.forwarded).giveUp read r.error).over ≠ some .clean := by
      intro s' h'
      split
      · exact contradict_unclean h'
      · exact giveUp_unclean (measure_unclean (take_unclean h' _ _ _) _) _
    refine key _ ?_
    split <;> exact h

theorem one_unclean (h : v.pub.over ≠ some .clean) (ev : ByteArray) : (Live.one x read v ev).pub.over ≠ some .clean := by
  simp only [Live.one]
  split
  · exact h
  · dsimp only
    split
    · exact passed_unclean h _ _
    · exact translated_unclean h _

theorem all_unclean (evs : List ByteArray) : ∀ {v : Live σ}, v.pub.over ≠ some .clean →
    (evs.foldl (Live.one x read) v).pub.over ≠ some .clean := by
  induction evs with
  | nil => exact fun h => h
  | cons ev t ih => exact fun h => ih (one_unclean h ev)

/-- What a provider writes does not make its answer whole; its last event does (`clean_whole`). -/
theorem fed_unclean (h : v.pub.over ≠ some .clean) (b : ByteArray) : (Live.fed x read v b).pub.over ≠ some .clean := by
  simp only [Live.fed]
  split
  · exact h
  · split
    · rw [rest_pub]; exact interrupt_unclean (s := { v.pub with out := #[] }) h _
    · have fold := all_unclean (x := x) (read := read)
        (Stream.split b v.pub.tail v.pub.blank).1.toList
        (v := ⟨v.core, { v.pub with
          out := #[], line := ‹Nat›, tail := .empty, blank := (Stream.split b v.pub.tail v.pub.blank).2.2 }⟩) h
      rw [Array.foldl_toList] at fold
      split
      · rw [rest_pub]
        simp only
        split
        · refine interrupt_unclean ?_ _
          exact fold
        · exact fold
      · rw [rest_pub]
        split
        · exact fold
        · exact one_unclean fold _

theorem ending_done (r : Fed) (cause : Option Fault) : (s.ending read r cause).done = true := by
  have contradicted : ∀ s' : Impl.Edge.Stream, (s'.contradict read).done = true := fun _ => contradict_done
  have interrupted : ∀ s' : Impl.Edge.Stream, (s'.interrupt read cause).done = true := by
    intro s'
    simp only [Stream.interrupt]
    split <;> simp [Impl.Edge.Stream.done, Stream.stop, Stream.lose]
  have closed : ∀ s' : Impl.Edge.Stream, (s'.close read).done = true := by
    intro s'
    simp only [Impl.Edge.Stream.close]
    split
    · simp only [Stream.refuse]
      split <;> simp [Impl.Edge.Stream.done, Stream.stop, Stream.lose]
    · simp [Impl.Edge.Stream.done]
  simp only [Impl.Edge.Stream.ending]
  repeat' split
  all_goals first | assumption | exact contradicted _ | exact interrupted _ | exact closed _

/-- The end of the provider's answer is the end of the stream. -/
theorem close_done (cause : Option Fault) : (Live.close x read cause v).pub.done = true := by
  have key : ∀ w : Live σ, (if w.pub.done then Live.rest x w else
      ⟨(x.finish w.core (if w.pub.passes then !w.pub.held.isEmpty else cause.isNone)).1,
        w.pub.ended read (x.finish w.core (if w.pub.passes then !w.pub.held.isEmpty else cause.isNone)).2 cause⟩ : Live σ).pub.done
        = true := by
    intro w
    split
    · rw [rest_pub]; assumption
    · next hd =>
      simp only [Impl.Edge.Stream.ended, hd, Bool.false_eq_true, ite_false]
      split
      · simp [Impl.Edge.Stream.done, Stream.lose]
      · exact ending_done _ _
  simp only [Live.close]
  split
  · assumption
  · exact key _

/-- With the provider's last event the stream is over: the host has nothing to wait for. -/
theorem whole_over {b : ByteArray} (h : (Live.fed x read v b).whole x = true) : (Live.bytes x read v b).pub.done = true := by
  simp only [Live.bytes, h, ite_true]
  exact close_done _

/-- And a stream is over whole, while the provider's connection is open, by that event alone. -/
theorem clean_whole {b : ByteArray} (hd : v.pub.done = false) (h : (Live.bytes x read v b).pub.over = some .clean) :
    (Live.fed x read v b).whole x = true := by
  simp only [Live.bytes] at h
  split at h
  · assumption
  · exact absurd h (fed_unclean (by simp [(not_done hd).1]) b)

/-- Nothing of the provider's is read after it, be it in the same bytes. -/
theorem whole_read (h : v.whole x = true) (ev : ByteArray) : Live.one x read v ev = v := by
  obtain ⟨core, s⟩ := v
  simp [Live.one, h]

/-- A client that leaves before its answer begins tells nothing of the deployment, wherever the stream is. -/
theorem left (hd : v.pub.done = false) (hs : v.pub.started = false) :
    ∃ f, (Live.finish x read (some .gone) v).pub.lost = some f ∧ f.counts = none := by
  have key : ∀ (s : Impl.Edge.Stream) (r : Fed), s.done = false → s.started = false →
      ∃ f, (s.ended read r (some .gone)).lost = some f ∧ f.counts = none := by
    intro s r h h'
    simp [Impl.Edge.Stream.ended, Impl.Edge.Stream.lose, h, h', attempt, told]
  obtain ⟨core, s⟩ := v
  have hd : ({ s with out := #[] } : Impl.Edge.Stream).done = false := hd
  unfold Live.finish Live.close
  simp only [Option.isNone_some, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
  rw [if_neg (by rw [hd]; exact Bool.false_ne_true), if_neg (by rw [hd]; exact Bool.false_ne_true)]
  exact key _ _ hd hs

/-- Only a stream whose closing event came is complete. -/
theorem complete_clean {s : Impl.Edge.Stream} (h : s.complete = true) : s.over = some .clean := by
  simp only [Impl.Edge.Stream.complete, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- An answer that could not be charged never gets its closing event. -/
theorem uncharged (h : Lives x c read v) :
    (Live.settled .failed v).pub.last = [] ∧
      ∀ p ∈ (Live.settled .failed v).pub.out, ∃ o k m, p = .text (errorEvent c.kind o k m) := by
  have g := lives_good h
  simp only [Live.settled, Impl.Edge.Stream.settled]
  split
  · split
    · refine ⟨rfl, fun p hp => ?_⟩
      simp only [List.mem_toArray, List.mem_singleton] at hp
      rw [hp, g.call]
      exact ⟨_, _, _, rfl⟩
    · exact ⟨rfl, by simp⟩
  · next ho hn => simp at hn
  · next hn =>
    refine ⟨?_, by simp⟩
    by_cases hl : v.pub.last = []
    · exact hl
    · exact absurd rfl (hn (g.waits hl) · )

/-! ## Under a policy with an answer for every failure -/

/-- A closing or an ordinary event of the answer, an answer the operator wrote, or the gateway's word
on its own limits: nothing a provider said of its failure. -/
theorem early_covered (hc : Failure.Covered c.policy) {p : Piece} (h : Early c read p) :
    (∃ t t' ev ps, event c read t ev = (t', .event ps false) ∧ p ∈ ps) ∨
    (∃ r n, Failure.Written c.policy r ∧ p = .text (ruleEvent c.kind n r)) ∨
    (∃ o k m, p = .text (errorEvent c.kind o k m)) := by
  cases h with
  | event he hp => exact .inl ⟨_, _, _, _, he, hp⟩
  | failure he hp =>
    obtain ⟨r, n, hr, rfl⟩ := Failure.event_covered hc he
    simp only [List.mem_singleton] at hp
    exact .inr (.inl ⟨r, n, hr, hp⟩)
  | stop =>
    rename_i seq origin code message
    obtain ⟨r, hr, he⟩ := Failure.stop_covered hc seq origin code message
    exact .inr (.inl ⟨r, seq, hr, by rw [he]⟩)
  | own => exact .inr (.inr ⟨_, _, _, rfl⟩)

/-- What is shown of an event under a view that writes events anew: the mark of the end, or the
view's document. The provider's other lines are never passed on. -/
theorem event_written {t t' : Told} {ev : String} {ps : List Piece} {last : Bool}
    (hs : (c.view true).strip = true) (hp : c.plain = false) (hn : c.policy.isSome = true)
    (h : event c read t ev = (t', .event ps last)) :
    ps = [.text "data: [DONE]\n\n"] ∨
    ∃ type ms ids d, frame c (c.view true) ids true ms = some d ∧
      ps = print ((if type = "" then "" else "event: " ++ type ++ "\n") ++ "data: ") d "\n\n" := by
  simp only [event, hs, hp, ite_true, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  repeat' split at h
  all_goals simp only [Prod.mk.injEq, Shown.event.injEq, reduceCtorEq, and_false] at h
  · exact .inl h.2.1.symm
  · next hh => simp [hh.1.1.1.2] at hn
  · next hf => exact .inr ⟨_, _, _, _, hf, by simpa [write, hs] using h.2.1.symm⟩

end Edge.Stream
