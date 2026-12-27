import Spec

/-! Plain reasoning through the chat reader for histories of arbitrary length. -/
namespace Critic.PlainHistory
open Spec

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- A nonempty string, carried by either name, by both, or with an empty companion. -/
def carries (m : Json) (r : String) : Prop :=
  m.getStr "role" = some "assistant" ∧ Client.get m "provant" = none ∧ r ≠ "" ∧
  (Client.get m "reasoning_content", Client.get m "reasoning") ∈
    [(some (.str r),none), (none,some (.str r)), (some (.str r),some (.str r)),
     (some (.str r),some (.str "")), (some (.str ""),some (.str r))]

def thought (r : String) : Part := ⟨.reasoning r,none,false⟩

private theorem unsigned {m : Json} {r : String} (i : Nat) (h : carries m r) :
    Client.unsigned i (Client.get m "reasoning_content") (Client.get m "reasoning") =
      .ok [thought r] := by
  obtain ⟨_, _, ne, h⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with p | p | p | p | p <;> simp [Client.unsigned, p.1, p.2, ne, thought]

private theorem ok_bind {ε α β : Type} {a : Except ε α} {f : α → Except ε β} {b : β}
    (h : (a >>= f) = .ok b) : ∃ v, a = .ok v ∧ f v = .ok b := by
  cases a with
  | error e => contradiction
  | ok x => exact ⟨x, rfl, h⟩

private theorem map_member {ε α β : Type} (f : α → Except ε β) (xs : List α) (ys : List β)
    (x : α) (mem : x ∈ xs) (h : xs.mapM f = .ok ys) : ∃ y ∈ ys, f x = .ok y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b,hb,h⟩ := ok_bind h
    obtain ⟨bs,hbs,h⟩ := ok_bind h
    change Except.ok (b :: bs) = Except.ok ys at h
    cases h
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,List.mem_cons_self,hb⟩
    obtain ⟨y,hy,he⟩ := ih bs mem hbs
    exact ⟨_,List.mem_cons_of_mem _ hy,he⟩

private def readRow (x : Nat × Json) : Client.R (Option (Bool × Turn × Nat)) :=
  (Client.turnOf x.1 x.2).map fun o => o.map fun (b,t) => (b,t,x.1)

private theorem readRow_keeps {i : Nat} {m : Json} {r : String} (hc : carries m r)
    {v : Option (Bool × Turn × Nat)} (h : readRow (i,m) = .ok v) :
    ∃ rest, v = some (false, ⟨.assistant, thought r :: rest⟩,i) := by
  have hu := unsigned i hc
  change (Client.turnOf i m).map _ = .ok v at h
  simp only [Client.turnOf, hc.1] at h
  cases ha : Client.assistantParts i m with
  | error e => simp [ha, bind, Except.bind, Except.map] at h
  | ok parts =>
    rw [ha] at h
    unfold Client.assistantParts at ha
    obtain ⟨text,_,ha⟩ := ok_bind ha
    simp only [hc.2.1, hu] at ha
    split at ha <;> obtain ⟨calls,_,ha⟩ := ok_bind ha <;>
      simp only [bind, Except.bind, pure, Except.pure, List.cons_append, List.nil_append, Except.ok.injEq] at ha <;>
      subst parts <;> simp [bind, Except.bind, pure, Except.pure, Except.map] at h <;>
      subst v <;> exact ⟨_,rfl⟩

private theorem grouped {t : Turn} {k : Nat} {rows : List (Bool × Turn × Nat)}
    (h : (false,t,k) ∈ rows) : (false,t,k) ∈ Client.groupTools rows := by
  induction rows with
  | nil => contradiction
  | cons x xs ih =>
    rcases x with ⟨b,u,i⟩
    change (false,t,k) ∈ (match Client.groupTools xs with
      | (true, v, _) :: rest => if b then (true, (⟨.user, u.parts ++ v.parts⟩ : Turn), i) :: rest else (b,u,i) :: Client.groupTools xs
      | _ => (b,u,i) :: Client.groupTools xs)
    rcases List.mem_cons.mp h with h | h
    · cases h
      split <;> simp
    · have h' := ih h
      cases he : Client.groupTools xs with
      | nil => rw [he] at h'; contradiction
      | cons a rest =>
        rcases a with ⟨d,v,j⟩
        rw [he] at h'
        cases b <;> cases d <;> simp_all

private theorem keep_index {m : Json} {r : String} (hc : carries m r) (xs : List Json)
    (k i : Nat) (h : (i,m) ∈ indexed xs k) :
    (i,m) ∈ indexed (xs.drop (xs.takeWhile Client.isSystem).length)
      ((xs.takeWhile Client.isSystem).length + k) := by
  induction xs generalizing k with
  | nil => simp [indexed] at h
  | cons x xs ih =>
    by_cases hx : Client.isSystem x = true
    · have hm : Client.isSystem m = false := by simp [Client.isSystem, hc.1]
      have hn : m ≠ x := by intro e; subst x; simp [hm] at hx
      simp only [indexed, List.mem_cons, Prod.mk.injEq, hn, and_false, false_or] at h
      simp only [List.takeWhile_cons, hx, ite_true, List.length_cons, List.drop_succ_cons]
      rw [show (xs.takeWhile Client.isSystem).length + 1 + k = (xs.takeWhile Client.isSystem).length + (k+1) by omega]
      exact ih (k+1) h
    · simpa [List.takeWhile_cons, hx] using h

/-- The neutral reader retains the thought at the original message index, even for an
otherwise empty assistant. Arbitrary leading instructions and tool groups are allowed. -/
theorem read_keeps {ms : List Json} {sys : List Part} {ts : List (Turn × Nat)}
    (read : Client.conversation ms = .ok (sys,ts)) {i : Nat} {m : Json} {r : String}
    (mem : (i,m) ∈ indexed ms) (hc : carries m r) :
    ∃ rest, (⟨.assistant,thought r :: rest⟩,i) ∈ ts := by
  have finish (s : List Part) (rows : List (Nat × Json)) (kept : (i,m) ∈ rows)
      (ok : (rows.mapM readRow >>= fun vs =>
        Except.ok (s, (Client.groupTools vs.reduceOption).map fun x => x.2)) = .ok (sys,ts)) :
      ∃ rest, (⟨.assistant,thought r :: rest⟩,i) ∈ ts := by
    obtain ⟨vs,hvs,he⟩ := ok_bind ok
    cases he
    obtain ⟨v,hv,hr⟩ := map_member readRow rows vs (i,m) kept hvs
    obtain ⟨rest,rfl⟩ := readRow_keeps hc hr
    have hs : (false, ⟨.assistant,thought r :: rest⟩,i) ∈ vs.reduceOption := by
      exact List.mem_filterMap.mpr ⟨_,hv,rfl⟩
    exact ⟨rest,List.mem_map.mpr ⟨_,grouped hs,rfl⟩⟩
  cases ms with
  | nil => simp [indexed] at mem
  | cons x xs =>
    simp only [Client.conversation] at read
    split at read
    · rename_i hx
      have hn : m ≠ x := by intro e; subst x; simp [Client.isSystem,hc.1] at hx
      simp only [indexed, List.mem_cons, Prod.mk.injEq, hn, and_false, false_or] at mem
      obtain ⟨_,_,read⟩ := ok_bind read
      obtain ⟨ps,_,read⟩ := ok_bind read
      split at read
      · exact finish ps _ mem read
      · obtain ⟨qs,_,read⟩ := ok_bind read
        exact finish _ _ (keep_index hc xs 1 i mem) read
    · exact finish [] _ mem read

end Critic.PlainHistory
