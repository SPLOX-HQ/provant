import Impl.Edge.Scrub
/-
The texts Impl/Edge/Scrub.lean cleans: what is not in one afterwards, and that a text with nothing to
hide is left as it is. Edge/Scrub.lean states the laws.
-/
namespace Edge.Scrub
open Spec Spec.Edge Impl.Edge Impl.Edge.Scrub

/-- `w` is somewhere in `s`. -/
def Within (w s : String) : Prop := ∃ a b, s.toList = a ++ w.toList ++ b

/-- A character of a scheme. -/
def schemeChar (c : Char) : Bool := letter c || digit c || c == '+' || c == '.' || c == '-'

/-- A URL is somewhere in the text: a scheme, `://` and a character that can follow it. -/
def HasUrl (s : String) : Prop :=
  ∃ a c x d b, s.toList = a ++ c :: x ++ ':' :: '/' :: '/' :: d :: b ∧ letter c ∧ (∀ y ∈ x, schemeChar y) ∧ inUrl d

/-- What a client may read: a text with no hidden word and no URL in it. -/
structure Safe (r : Redact) (s : String) : Prop where
  words : ∀ w ∈ r.words, ¬ Within w.1 s
  url : ¬ HasUrl s

/-! ## The hidden words -/

theorem place_lt {n : Nat} (h : 0 < n) (f : Nat → UInt8) (i : Nat) : place n f i < n := by
  unfold place
  dsimp only
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.div_lt_of_lt_mul
  refine (Nat.mul_lt_mul_right h).mpr ?_
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (UInt64.toNat_lt _)

theorem place_congr (n : Nat) (f g : Nat → UInt8) (i j : Nat) (h : ∀ k < 8, f (i + k) = g (j + k)) :
    place n f i = place n g j := by
  unfold place
  rw [show f i = g j from h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem size_zeros (k : Nat) : 0 < (zeros k).size := by
  induction k with
  | zero => simp [zeros, ByteArray.size]
  | succ k ih => simp only [zeros, ByteArray.size_append]; omega

theorem size_set (m : ByteArray) (p : Nat) (v : UInt8) : (m.set! p v).size = m.size := by
  cases m; simp [ByteArray.set!, ByteArray.size]

theorem get_set_self (m : ByteArray) (p : Nat) (v : UInt8) (h : p < m.size) : (m.set! p v).get! p = v := by
  cases m; simp only [ByteArray.set!, ByteArray.get!]
  exact Array.getElem!_set!_self _ _ _ h

theorem get_set_ne (m : ByteArray) (p q : Nat) (v : UInt8) (h : p ≠ q) : (m.set! p v).get! q = m.get! q := by
  cases m; simp only [ByteArray.set!, ByteArray.get!]
  exact Array.getElem!_set!_ne _ _ _ _ h

theorem size_mark (b : ByteArray) (s i : Nat) : ∀ m : ByteArray, (mark b s i m).size = m.size := by
  induction i with
  | zero => intro m; rfl
  | succ i ih => intro m; exact (ih _).trans (size_set ..)

theorem mark_keeps (b : ByteArray) (s p i : Nat) :
    ∀ m : ByteArray, p < m.size → m.get! p = 1 → (mark b s i m).get! p = 1 := by
  induction i with
  | zero => intro m _ h; exact h
  | succ i ih =>
    intro m hp h
    refine ih _ (Nat.lt_of_lt_of_eq hp (size_set ..).symm) ?_
    by_cases e : place m.size b.get! (s + i) = p
    · rw [e]; exact get_set_self _ _ _ hp
    · exact (get_set_ne _ _ _ _ e).trans h

theorem mark_marks (b : ByteArray) (s j i : Nat) : ∀ m : ByteArray, 0 < m.size → j < i →
    (mark b s i m).get! (place m.size b.get! (s + j)) = 1 := by
  induction i with
  | zero => intro m _ h; omega
  | succ i ih =>
    intro m hm h
    by_cases e : j = i
    · subst e
      exact mark_keeps b s _ j _ (Nat.lt_of_lt_of_eq (place_lt hm ..) (size_set ..).symm)
        (get_set_self _ _ _ (place_lt hm ..))
    · have := ih (m.set! (place m.size b.get! (s + i)) 1) (Nat.lt_of_lt_of_eq hm (size_set ..).symm) (by omega)
      rw [size_set] at this
      exact this

theorem get_eq {b : ByteArray} {i : Nat} (h : i < b.size) : b.get! i = b[i] := by
  cases b with | mk d =>
  simp only [ByteArray.get!, ByteArray.getElem_eq_getElem_data]
  exact getElem!_pos d i h

theorem byte_eq {w : String} {i : Nat} (h : i < w.utf8ByteSize) : byte w i = w.toByteArray.get! i := by
  have h' : (⟨i⟩ : String.Pos.Raw) < w.rawEndPos := by simpa [String.Pos.Raw.lt_iff] using h
  rw [byte, dite_eq_left h', String.getUTF8Byte_eq_getElem, get_eq]

theorem within_bytes {w s : String} (h : Within w s) :
    ∃ n, n + w.utf8ByteSize ≤ s.utf8ByteSize ∧ ∀ i < w.utf8ByteSize, byte w i = s.toByteArray.get! (n + i) := by
  obtain ⟨a, b, h⟩ := h
  have hs : s = String.ofList a ++ w ++ String.ofList b := by
    apply String.toList_inj.mp; simp [String.toList_append, h]
  subst hs
  refine ⟨(String.ofList a).utf8ByteSize, by simp only [String.utf8ByteSize_append]; omega, ?_⟩
  intro i hi
  rw [byte_eq hi, String.toByteArray_append, String.toByteArray_append]
  have hi' : i < w.toByteArray.size := hi
  have h1 : (String.ofList a).utf8ByteSize + i < ((String.ofList a).toByteArray ++ w.toByteArray).size := by
    rw [ByteArray.size_append]; exact Nat.add_lt_add_left hi' _
  have h2 : (String.ofList a).utf8ByteSize + i
      < ((String.ofList a).toByteArray ++ w.toByteArray ++ (String.ofList b).toByteArray).size := by
    rw [ByteArray.size_append]; omega
  rw [get_eq hi', get_eq h2, ByteArray.getElem_append_left h1, ByteArray.getElem_append_right (by
    show (String.ofList a).utf8ByteSize ≤ _; omega)]
  congr 1
  show i = (String.ofList a).utf8ByteSize + i - (String.ofList a).utf8ByteSize
  omega

/-- A word that is in a text is not told apart by the text's marks. -/
theorem may_of_within {w s : String} (h : Within w s) : may (marks s) w = true := by
  obtain ⟨n, hn, hb⟩ := within_bytes h
  have size : (marks s).table.size = (zeros (s.toUTF8.size / 32 + 1).log2).size := size_mark ..
  have all : ∀ i, i ≤ w.utf8ByteSize - 7 → marked (marks s).table w i = true := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have same := place_congr (marks s).table.size (byte w) s.toByteArray.get! i (n + i) fun k hk => by
        rw [hb (i + k) (by omega), Nat.add_assoc]
      rw [marked, ih (by omega), Bool.and_true, beq_iff_eq, same, size]
      have := mark_marks s.toByteArray 0 (n + i) (s.utf8ByteSize - 7) _ (size_zeros (s.toUTF8.size / 32 + 1).log2)
        (by omega)
      rw [Nat.zero_add] at this
      exact this
  rw [may, all _ (Nat.le_refl _), Bool.and_true, decide_eq_true_eq]
  show w.utf8ByteSize ≤ s.utf8ByteSize
  omega

theorem starts_iff : ∀ w cs : List Char, starts w cs = true ↔ ∃ y, cs = w ++ y
  | [], cs => by simp [starts]
  | a :: w, [] => by simp [starts]
  | a :: w, c :: t => by
    rw [starts, Bool.and_eq_true, beq_iff_eq, starts_iff w t]
    constructor
    · rintro ⟨rfl, y, rfl⟩; exact ⟨y, rfl⟩
    · rintro ⟨y, h⟩; injection h with h1 h2; exact ⟨h1.symm, y, h2⟩

theorem has_iff (w : List Char) : ∀ cs : List Char, has w cs = true ↔ ∃ x y, cs = x ++ w ++ y
  | [] => by
    rw [has, List.isEmpty_iff]
    constructor
    · rintro rfl; exact ⟨[], [], rfl⟩
    · rintro ⟨x, y, h⟩; simp at h; exact h.2.1
  | c :: t => by
    rw [has, Bool.or_eq_true, starts_iff, has_iff w t]
    constructor
    · rintro (⟨y, h⟩ | ⟨x, y, h⟩)
      · exact ⟨[], y, h⟩
      · exact ⟨c :: x, y, by rw [h]; rfl⟩
    · rintro ⟨x, y, h⟩
      cases x with
      | nil => exact .inl ⟨y, h⟩
      | cons d x => injection h with _ h; exact .inr ⟨x, y, h⟩

/-- What `shows` passes has no hidden word in it. -/
theorem shows_iff (r : Redact) (s : String) : shows r s = false ↔ ∀ w ∈ r.words, ¬ Within w.1 s := by
  constructor
  · intro h w hw hin
    have : shows r s = true := List.any_eq_true.mpr
      ⟨w, hw, by rw [may_of_within hin, Bool.true_and]; exact (has_iff _ _).mpr hin⟩
    rw [h] at this; contradiction
  · intro h
    rw [Bool.eq_false_iff]; intro e
    obtain ⟨w, hw, e⟩ := List.any_eq_true.mp e
    rw [Bool.and_eq_true] at e
    exact h w hw ((has_iff _ _).mp e.2)

/-! ## No URL is left -/

/-- How much of a URL a text ends with: nothing, a scheme, that and `:`, `:/`, `://`, or one is in it. -/
inductive Seen where
  | no | scheme | colon | slash | slashes | url
  deriving DecidableEq

def Seen.next (q : Seen) (c : Char) : Seen :=
  match q with
  | .url => .url
  | .slashes => if inUrl c then .url else .no
  | .slash => if c == '/' then .slashes else if letter c then .scheme else .no
  | .colon => if c == '/' then .slash else if letter c then .scheme else .no
  | .scheme => if schemeChar c then .scheme else if c == ':' then .colon else .no
  | .no => if letter c then .scheme else .no

def Seen.of (q : Seen) (cs : List Char) : Seen := cs.foldl Seen.next q

theorem of_append (q : Seen) (a b : List Char) : q.of (a ++ b) = (q.of a).of b := List.foldl_append

theorem of_cons (q : Seen) (c : Char) (cs : List Char) : q.of (c :: cs) = (q.next c).of cs := rfl

theorem of_url (cs : List Char) : Seen.of .url cs = .url := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact ih

theorem letter_inUrl {c : Char} (h : letter c = true) : inUrl c = true := by
  unfold letter at h; unfold inUrl
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> (rintro rfl; revert h; decide)

theorem digit_inUrl {c : Char} (h : digit c = true) : inUrl c = true := by
  unfold digit at h; unfold inUrl
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> (rintro rfl; revert h; decide)

theorem letter_scheme {c : Char} (h : letter c = true) : schemeChar c = true := by simp [schemeChar, h]

theorem letter_ne {c d : Char} (h : letter c = true) (hd : letter d = false) : (c == d) = false := by
  rw [beq_eq_false_iff_ne]; rintro rfl; rw [h] at hd; contradiction

theorem next_letter {q : Seen} {c : Char} (h : letter c = true) :
    q.next c = if q = .url ∨ q = .slashes then .url else .scheme := by
  cases q <;> simp [Seen.next, h, letter_scheme h, letter_inUrl h, letter_ne h (d := '/') (by decide)]

theorem of_scheme : ∀ x : List Char, (∀ y ∈ x, schemeChar y) → Seen.of .scheme x = .scheme
  | [], _ => rfl
  | y :: x, h => by
    rw [of_cons, Seen.next, ite_eq_left (h y (by simp))]; exact of_scheme x fun z hz => h z (by simp [hz])

theorem of_hasUrl {s : String} (h : HasUrl s) : Seen.of .no s.toList = .url := by
  obtain ⟨a, c, x, d, b, hs, hc, hx, hd⟩ := h
  have h1 : (Seen.of .no a).next c = .scheme ∨ (Seen.of .no a).next c = .url := by
    rw [next_letter hc]; split <;> simp
  rw [hs, of_append, of_append]
  simp only [of_cons]
  rcases h1 with h | h
  · rw [h, of_scheme x hx, show Seen.next (Seen.next (Seen.next .scheme ':') '/') '/' = .slashes by decide,
      show Seen.next .slashes d = .url by simp [Seen.next, hd], of_url]
  · rw [h, of_url]
    simp only [Seen.next, of_url]

/-- What `urls` keeps: the text so far has no URL, and what is left does not complete one. -/
structure Kept (out : List Char) (start : Option (List Char)) (inside : Bool) (t : List Char) : Prop where
  url : Seen.of .no out.reverse ≠ .url
  begun : ∀ b, start = some b →
    Seen.of .no out.reverse = .scheme ∧ Seen.of .no b.reverse ≠ .url ∧ Seen.of .no b.reverse ≠ .slashes
  open_ : start = none → Seen.of .no out.reverse ≠ .scheme
  colon : Seen.of .no out.reverse = .colon → opens t = false
  slash : Seen.of .no out.reverse = .slash → ∀ d r, t = '/' :: d :: r → inUrl d = false
  slashes : Seen.of .no out.reverse = .slashes → ∀ d r, t = d :: r → inUrl d = false
  inside : inside = true → Seen.of .no out.reverse = .no ∧ start = none

theorem urlMark_eq : urlMark.reverse = ['[', 'u', 'r', 'l', ']'] := by
  rw [urlMark, List.reverse_reverse]; exact String.toList_ofList (l := ['[', 'u', 'r', 'l', ']'])

theorem next_mark {q : Seen} (h : q ≠ .url) (h' : q ≠ .slashes) : q.of urlMark.reverse = .no := by
  rw [urlMark_eq]; cases q <;> first | contradiction | decide

theorem urls_kept : ∀ (cs out : List Char) (start : Option (List Char)) (inside : Bool), Kept out start inside cs →
    Seen.of .no (urls out start inside cs).reverse ≠ .url := by
  intro cs
  induction cs with
  | nil => intro out _ _ h; exact h.url
  | cons c t ih =>
    intro out start inside h
    have push : Seen.of .no (c :: out).reverse = (Seen.of .no out.reverse).next c := by
      rw [List.reverse_cons, of_append]; rfl
    unfold urls
    split
    · next hi =>
      simp only [Bool.and_eq_true] at hi
      obtain ⟨hq, rfl⟩ := h.inside hi.1
      refine ih _ _ _ ⟨h.url, nofun, h.open_, ?_, ?_, ?_, fun _ => ⟨hq, rfl⟩⟩ <;> (intro e; rw [hq] at e; contradiction)
    · split
      · next hl =>
        have hs : Seen.of .no out.reverse ≠ .slashes := fun e => by
          have := h.slashes e c t rfl; rw [letter_inUrl hl] at this; contradiction
        have hq : Seen.of .no (c :: out).reverse = .scheme := by
          rw [push, next_letter hl, ite_eq_right (by simp [h.url, hs])]
        refine ih _ _ _ ⟨by rw [hq]; decide, ?_, ?_, ?_, ?_, ?_, nofun⟩
        · intro b hb
          refine ⟨hq, ?_⟩
          cases start with
          | some b' => simp only [Option.some.injEq] at hb; subst hb; exact (h.begun _ rfl).2
          | none => simp only [Option.some.injEq] at hb; subst hb; exact ⟨h.url, hs⟩
        · cases start <;> nofun
        · intro e; rw [hq] at e; contradiction
        · intro e; rw [hq] at e; contradiction
        · intro e; rw [hq] at e; contradiction
      · next hl =>
        split
        · next hd =>
          have hsch : schemeChar c = true := by
            simp only [schemeChar]; simp only [Bool.or_eq_true] at hd ⊢; rcases hd with ((h | h) | h) | h <;> simp [h]
          have hin : inUrl c = true := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hd
            rcases hd with ((h | rfl) | rfl) | rfl
            · exact digit_inUrl h
            all_goals decide
          have hsl : (c == '/') = false := by
            rw [beq_eq_false_iff_ne]; rintro rfl; revert hsch; decide
          have hs : Seen.of .no out.reverse ≠ .slashes := fun e => by
            have := h.slashes e c t rfl; rw [hin] at this; contradiction
          have hu := h.url
          have hq : Seen.of .no (c :: out).reverse = if Seen.of .no out.reverse = .scheme then .scheme else .no := by
            rw [push]; revert hs hu
            cases Seen.of .no out.reverse <;> simp [Seen.next, hl, hsch, hsl]
          cases start with
          | some b =>
            have hb := h.begun b rfl
            rw [ite_eq_left hb.1] at hq
            refine ih _ _ _ ⟨by rw [hq]; decide, ?_, nofun, ?_, ?_, ?_, nofun⟩
            · intro b' e; injection e with e; subst e; exact ⟨hq, hb.2⟩
            all_goals (intro e; rw [hq] at e; contradiction)
          | none =>
            rw [ite_eq_right (h.open_ rfl)] at hq
            refine ih _ _ _ ⟨by rw [hq]; decide, nofun, fun _ => by rw [hq]; decide, ?_, ?_, ?_, nofun⟩
            all_goals (intro e; rw [hq] at e; contradiction)
        · next hd =>
          have hsch : schemeChar c = false := by
            rw [Bool.eq_false_iff]; intro e; apply hd
            simp only [schemeChar, Bool.or_eq_true] at e ⊢; rcases e with (((h | h) | h) | h) | h
            · exact absurd h hl
            all_goals simp [h]
          split
          · next b =>
            have hb := h.begun b rfl
            split
            · -- a URL begins: the mark in its place
              have hq : Seen.of .no (urlMark ++ b).reverse = .no := by
                rw [List.reverse_append, of_append]
                exact next_mark hb.2.1 hb.2.2
              refine ih _ _ _ ⟨by rw [hq]; decide, nofun, fun _ => by rw [hq]; decide, ?_, ?_, ?_, fun _ => ⟨hq, rfl⟩⟩
              all_goals (intro e; rw [hq] at e; contradiction)
            · next ho =>
              have hq : Seen.of .no (c :: out).reverse = if c == ':' then .colon else .no := by
                rw [push, hb.1]; simp [Seen.next, hsch]
              refine ih _ _ _ ⟨?_, nofun, fun _ => ?_, ?_, ?_, ?_, nofun⟩
              · rw [hq]; split <;> decide
              · rw [hq]; split <;> decide
              · intro e
                rw [hq] at e
                split at e
                · next hc => simpa [hc] using ho
                · contradiction
              all_goals (intro e; rw [hq] at e; split at e <;> contradiction)
          · -- no scheme before it
            have hu := h.url
            have ho := h.open_ rfl
            have hc := h.colon
            have hs := h.slash
            have hss := h.slashes
            refine ih _ _ _ ⟨?_, nofun, fun _ => ?_, ?_, ?_, ?_, nofun⟩ <;> rw [push] <;> revert hu ho hc hs hss <;>
              cases Seen.of .no out.reverse <;> simp only [Seen.next, hl, hsch, ne_eq, not_true_eq_false, false_implies,
                implies_true, not_false_eq_true, true_implies, reduceCtorEq, Bool.false_eq_true, ite_false]
            all_goals intros
            all_goals (first
              | (split at * <;> simp_all [opens]; done)
              | (simp_all [opens]; done))

theorem hosts_text : ∀ (rev : List Char) (h : Host) (n : Nat) (closed : Bool) (cs : List Char) (names : List Bool),
    (hosts h n closed cs names rev).1 = rev.reverse ++ cs
  | [], _, _, _, _, _ => rfl
  | c :: t, h, n, closed, cs, names => by
    unfold hosts
    dsimp only
    split <;> rw [hosts_text t] <;> simp

/-- A mark of a host name stands only at a character a URL can have. -/
def Fair : List Char → List Bool → Prop
  | c :: t, n :: ns => (n = true → inUrl c = true) ∧ Fair t ns
  | _, _ => True

theorem before_name {h : Host} {p : Bool} {c : Char} (e : h.before p c = .name) : inUrl c = true := by
  unfold Host.before at e
  split at e
  · split at e <;> contradiction
  · split at e
    · split at e <;> contradiction
    · split at e
      · exact letter_inUrl ‹_›
      · split at e
        · next hd =>
          simp only [Bool.or_eq_true, beq_iff_eq] at hd
          rcases hd with hd | rfl
          · exact digit_inUrl hd
          · decide
        · contradiction

theorem hosts_fair : ∀ (rev : List Char) (h : Host) (n : Nat) (closed : Bool) (cs : List Char) (names : List Bool),
    Fair cs names → Fair (hosts h n closed cs names rev).1 (hosts h n closed cs names rev).2
  | [], _, _, _, _, _, hf => hf
  | c :: t, h, n, closed, cs, names, hf => by
    have : ∀ g : Host, (g = .name → inUrl c = true) →
        Fair (c :: cs) ((match g with | .name => true | _ => false) :: names) := by
      intro g hg
      refine ⟨?_, hf⟩
      cases g <;> simp_all
    unfold hosts
    dsimp only
    split <;> exact hosts_fair t _ _ _ _ _ (this _ before_name)

theorem address_inUrl {prev c : Char} {t : List Char} {name : Bool} (h : address prev c t name ≠ 0)
    (hn : name = true → inUrl c = true) : inUrl c = true := by
  unfold address at h
  split at h
  · next hc => rw [beq_iff_eq.mp hc]; decide
  · split at h
    · exact absurd rfl h
    · by_cases hd : digit c = true
      · exact digit_inUrl hd
      · rw [ite_eq_right hd] at h
        replace h : (if name then toPort 1 t
          else if c == 'l' && starts "ocalhost:".toList t then port 9 (t.drop 8) else 0) ≠ 0 := h
        split at h
        · exact hn ‹_›
        · split at h
          · next hl => simp only [Bool.and_eq_true, beq_iff_eq] at hl; rw [hl.1]; decide
          · exact absurd rfl h

theorem of_prefix {q : Seen} {a b : List Char} (h : q.of (a ++ b) ≠ .url) : q.of a ≠ .url := by
  intro e; rw [of_append, e, of_url] at h; exact h rfl

theorem address_mark {q : Seen} (h : q ≠ .url) (h' : q ≠ .slashes) : q.of "[address]".toList = .no := by
  rw [← chars_eq]; cases q <;> first | contradiction | decide

theorem addresses_url : ∀ (cs : List Char) (names : List Bool) (out : String) (prev : Char) (skip : Nat) (p : Seen),
    Fair cs names → p.of cs ≠ .url →
    Seen.of .no out.toList = .no ∨ (Seen.of .no out.toList = p ∧ skip = 0) →
    Seen.of .no (addresses out prev skip cs names).toList ≠ .url := by
  intro cs
  induction cs with
  | nil =>
    intro names out prev skip p _ hp hq
    unfold addresses
    rcases hq with h | h
    · rw [h]; decide
    · rw [h.1]; exact hp
  | cons c t ih =>
    intro names out prev skip p hf hp hq
    have hpu : p ≠ .url := by rintro rfl; exact hp (of_url _)
    cases names with
    | nil =>
      unfold addresses
      rcases hq with h | h
      · rw [h]; decide
      · rw [h.1]; exact hpu
    | cons name names =>
      unfold addresses
      obtain ⟨hn, hf⟩ := hf
      have hp' : (p.next c).of t ≠ .url := hp
      have hcu : p.next c ≠ .url := by intro e; rw [e] at hp'; exact hp' (of_url _)
      cases skip with
      | succ k =>
        refine ih names out c k (p.next c) hf hp' (.inl ?_)
        rcases hq with h | h
        · exact h
        · exact absurd h.2 (by simp)
      | zero =>
        dsimp only
        split
        · -- the character is copied
          refine ih names _ c 0 (p.next c) hf hp' ?_
          rw [String.toList_push, of_append]
          rcases hq with h | h
          · rw [h]
            by_cases hl : letter c = true
            · right
              refine ⟨?_, rfl⟩
              have : p.next c = .scheme := by
                rw [next_letter hl] at hcu ⊢; split at hcu <;> simp_all
              rw [this]; simp [Seen.of, Seen.next, hl]
            · left; simp [Seen.of, Seen.next, hl]
          · right; rw [h.1]; exact ⟨rfl, rfl⟩
        · -- an address begins: the mark in its place
          next n ha =>
          refine ih names _ c n (p.next c) hf hp' (.inl ?_)
          rw [String.toList_append, of_append]
          have hin : inUrl c = true := address_inUrl (by rw [ha]; simp) hn
          rcases hq with h | h
          · rw [h]; exact address_mark (by decide) (by decide)
          · rw [h.1]
            refine address_mark hpu ?_
            rintro rfl; apply hcu; simp [Seen.next, hin]

theorem network_url (cs : List Char) : Seen.of .no (network cs).toList ≠ .url := by
  unfold network
  refine addresses_url _ _ "" ' ' 0 .no (hosts_fair _ _ _ _ [] [] trivial) ?_ (.inl rfl)
  rw [hosts_text, List.append_nil]
  exact urls_kept _ [] none false ⟨by decide, nofun, fun _ => by decide, nofun, nofun, nofun, nofun⟩

theorem text_url (r : Redact) (s : String) : Seen.of .no (scrubText r s).toList ≠ .url := network_url _

/-! ## Messages -/

theorem size_cut (n : Nat) : ∀ (cs : List Char) (out : String), out.utf8ByteSize ≤ n →
    (cut n out cs).utf8ByteSize ≤ n := by
  intro cs
  induction cs with
  | nil => intro out h; exact h
  | cons c t ih =>
    intro out h
    unfold cut
    split
    · exact ih _ (by rw [String.utf8ByteSize_push]; assumption)
    · exact h

theorem generic_short (st : Nat) : (genericMessage st).utf8ByteSize ≤ 500 := by
  unfold genericMessage
  repeat' split
  all_goals decide

theorem size_short (t : String) :
    (if t.utf8ByteSize ≤ 500 then t else cut 500 "" t.toList).utf8ByteSize ≤ 500 := by
  split
  · assumption
  · exact size_cut _ _ _ (by decide)

/-- A message is the generic one, or one that `shows` passed. -/
theorem message_cases (r : Redact) (st : Nat) (m : String) :
    scrubMessage r st m = genericMessage st ∨
      (shows r (scrubMessage r st m) = false ∧ (scrubMessage r st m).utf8ByteSize ≤ 500) := by
  unfold scrubMessage
  split
  · exact .inl rfl
  · dsimp only
    have h := size_short (scrubText r m)
    generalize (if (scrubText r m).utf8ByteSize ≤ 500 then scrubText r m
      else cut 500 "" (scrubText r m).toList) = t at h ⊢
    split
    · exact .inl rfl
    · next hs => exact .inr ⟨Bool.eq_false_iff.mpr hs, h⟩

theorem message_short (r : Redact) (st : Nat) (m : String) : (scrubMessage r st m).utf8ByteSize ≤ 500 := by
  rcases message_cases r st m with h | h
  · rw [h]; exact generic_short st
  · exact h.2

theorem message_leaky (r : Redact) (st : Nat) (m : String) (h : leaky m = true) :
    scrubMessage r st m = genericMessage st := by
  simp [scrubMessage, h]

theorem cut_longest (n : Nat) : ∀ (cs : List Char) (out : String), ∃ y z, cs = y ++ z ∧
    (cut n out cs).toList = out.toList ++ y ∧ ∀ c ∈ z.head?, n < (cut n out cs).utf8ByteSize + c.utf8Size
  | [], out => ⟨[], [], rfl, by simp [cut], by simp⟩
  | c :: t, out => by
    unfold cut
    split
    · obtain ⟨y, z, h, e, l⟩ := cut_longest n t (out.push c)
      exact ⟨c :: y, z, by rw [h]; rfl, by rw [e, String.toList_push]; simp, l⟩
    · next h => exact ⟨[], c :: t, rfl, by simp, by simpa using h⟩

/-- A message is the generic one, or the longest beginning of the cleaned text that has 500 bytes at most. -/
theorem message_longest (r : Redact) (st : Nat) (m : String) :
    scrubMessage r st m = genericMessage st ∨ ∃ y, (scrubText r m).toList = (scrubMessage r st m).toList ++ y ∧
      ∀ c ∈ y.head?, 500 < (scrubMessage r st m).utf8ByteSize + c.utf8Size := by
  have hs : ∀ t : String, ∃ y, t.toList = (if t.utf8ByteSize ≤ 500 then t else cut 500 "" t.toList).toList ++ y ∧
      ∀ c ∈ y.head?, 500 < (if t.utf8ByteSize ≤ 500 then t else cut 500 "" t.toList).utf8ByteSize + c.utf8Size := by
    intro t; split
    · exact ⟨[], by simp, by simp⟩
    · obtain ⟨y, z, h, e, l⟩ := cut_longest 500 t.toList ""
      exact ⟨z, by rw [e, h]; rfl, l⟩
  unfold scrubMessage
  split
  · exact .inl rfl
  · dsimp only
    have h := hs (scrubText r m)
    generalize (if (scrubText r m).utf8ByteSize ≤ 500 then scrubText r m
      else cut 500 "" (scrubText r m).toList) = t at h ⊢
    split
    · exact .inl rfl
    · exact .inr h

theorem generic_url (st : Nat) : Seen.of .no (genericMessage st).toList ≠ .url := by
  rw [← chars_eq]
  unfold genericMessage
  repeat' split
  all_goals decide

theorem message_url (r : Redact) (st : Nat) (m : String) : ¬ HasUrl (scrubMessage r st m) := by
  intro h
  have h := of_hasUrl h
  rcases message_longest r st m with e | ⟨y, e, _⟩
  · rw [e] at h; exact generic_url st h
  · have := text_url r m
    rw [e] at this; exact of_prefix this h

theorem message_safe (r : Redact) (st : Nat) (m : String) :
    scrubMessage r st m = genericMessage st ∨ Safe r (scrubMessage r st m) := by
  rcases message_cases r st m with h | h
  · exact .inl h
  · exact .inr ⟨(shows_iff _ _).mp h.1, message_url r st m⟩

theorem message_blank (r : Redact) (st : Nat) (m : String) (h : ∀ c ∈ m.toList, space c = true) :
    scrubMessage r st m = genericMessage st := by
  have : Scrub.blank m = true := by rw [Scrub.blank, String.all_bool_eq, List.all_eq_true]; exact h
  simp [scrubMessage, this]

/-! ## Any other text of an error -/

/-- One look through a text with no hidden word in it is enough. -/
theorem string_eq (r : Redact) (s : String) : scrubString r s =
    if leaky s then "[internal]" else if shows r (scrubText r s) then "[internal]" else scrubText r s := by
  unfold scrubString
  split
  · rfl
  · show (if (shows r s || scrubText r s != s) && shows r (scrubText r s) then "[internal]" else scrubText r s) = _
    cases h : shows r s with
    | true => simp
    | false =>
      by_cases e : scrubText r s = s
      · rw [e]; simp [h]
      · rw [show (scrubText r s != s) = true by simpa using e, Bool.false_or, Bool.true_and]

theorem string_cases (r : Redact) (s : String) :
    scrubString r s = "[internal]" ∨ (scrubString r s = scrubText r s ∧ shows r (scrubString r s) = false) := by
  rw [string_eq]
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · next h => exact .inr ⟨rfl, Bool.eq_false_iff.mpr h⟩

theorem string_url (r : Redact) (s : String) : ¬ HasUrl (scrubString r s) := by
  intro h
  have h := of_hasUrl h
  rcases string_cases r s with g | g
  · rw [g, ← chars_eq] at h; revert h; decide
  · rw [g.1] at h; exact text_url r s h

theorem string_safe (r : Redact) (s : String) : scrubString r s = "[internal]" ∨ Safe r (scrubString r s) := by
  rcases string_cases r s with h | h
  · exact .inl h
  · exact .inr ⟨(shows_iff _ _).mp h.2, string_url r s⟩

/-! ## What has nothing to hide is left as it is -/

/-- Neither a digit nor a character an address or a URL cannot do without. -/
def Quiet (c : Char) : Prop := c ≠ ':' ∧ c ≠ '[' ∧ digit c = false

theorem urls_none : ∀ (cs out : List Char) (start : Option (List Char)), (∀ c ∈ cs, c ≠ ':') →
    (urls out start false cs).reverse = out.reverse ++ cs
  | [], out, _, _ => by simp [urls]
  | c :: t, out, start, h => by
    have hc : (c == ':') = false := beq_eq_false_iff_ne.mpr (h c (by simp))
    have ih := fun start => urls_none t (c :: out) start fun x hx => h x (by simp [hx])
    unfold urls
    simp only [Bool.false_and, Bool.false_eq_true, ite_false, hc]
    split
    · rw [ih]; simp
    · split
      · rw [ih]; simp
      · split <;> (rw [ih]; simp)

theorem hosts_none : ∀ (rev : List Char) (n : Nat) (closed : Bool) (cs : List Char) (names : List Bool),
    (∀ c ∈ rev, c ≠ ':') → (∀ b ∈ names, b = false) → names.length = cs.length →
    (∀ b ∈ (hosts .none n closed cs names rev).2, b = false) ∧
      (hosts .none n closed cs names rev).2.length = (hosts .none n closed cs names rev).1.length
  | [], _, _, _, _, _, hn, hl => ⟨hn, hl⟩
  | c :: t, n, closed, cs, names, h, hn, hl => by
    have hc : (c == ':') = false := beq_eq_false_iff_ne.mpr (h c (by simp))
    have hb : ∀ p, Host.before .none p c = .none := by
      intro p; unfold Host.before; rw [ite_eq_right (by rw [hc]; simp)]
      repeat' split
      all_goals first | rfl | contradiction
    have ih := fun n closed => hosts_none t n closed (c :: cs) (false :: names) (fun x hx => h x (by simp [hx]))
      (by intro b hb; rcases List.mem_cons.mp hb with rfl | hb; rfl; exact hn b hb) (by simp [hl])
    unfold hosts
    simp only [hb]
    split <;> exact ih _ _

theorem starts_mem : ∀ (w cs : List Char), starts w cs = true → ∀ x ∈ w, x ∈ cs := by
  intro w cs h x hx
  obtain ⟨y, rfl⟩ := (starts_iff w cs).mp h
  exact List.mem_append_left _ hx

theorem addresses_none : ∀ (cs : List Char) (names : List Bool) (out : String) (prev : Char), (∀ c ∈ cs, Quiet c) →
    (∀ b ∈ names, b = false) → names.length = cs.length → (addresses out prev 0 cs names).toList = out.toList ++ cs
  | [], names, out, prev, _, _, _ => by simp [addresses]
  | c :: t, [], out, prev, _, _, hl => by simp at hl
  | c :: t, b :: names, out, prev, h, hn, hl => by
    obtain ⟨h1, h2, h3⟩ := h c (by simp)
    have hb : b = false := hn b (by simp)
    have : address prev c t b = 0 := by
      unfold address
      rw [ite_eq_right (by simpa using h2)]
      split
      · rfl
      · rw [ite_eq_right (by simp [h3]), hb]
        have : starts "ocalhost:".toList t = false := by
          rw [Bool.eq_false_iff]; intro e
          have := starts_mem _ _ e ':' (by rw [← chars_eq]; decide)
          exact (h ':' (by simp [this])).1 rfl
        simp only [this, Bool.and_false, Bool.false_eq_true, ite_false]
    unfold addresses
    simp only [this]
    rw [addresses_none t names _ c (fun x hx => h x (by simp [hx])) (fun x hx => hn x (by simp [hx]))
      (by simpa using hl), String.toList_push]
    simp

theorem text_plain (r : Redact) (s : String) (hw : ∀ w ∈ r.words, ¬ Within w.1 s)
    (hq : ∀ c ∈ s.toList, Quiet c) : scrubText r s = s := by
  have hc : ∀ c ∈ s.toList, c ≠ ':' := fun c h => (hq c h).1
  have hu : (urls [] none false s.toList).reverse = s.toList := by rw [urls_none _ _ _ hc]; rfl
  have hr : ∀ c ∈ urls [] none false s.toList, c ≠ ':' := by
    intro c h; exact hc c (by rw [← hu]; exact List.mem_reverse.mpr h)
  obtain ⟨h1, h2⟩ := hosts_none (urls [] none false s.toList) 0 true [] [] hr (by simp) rfl
  have ht := hosts_text (urls [] none false s.toList) .none 0 true [] []
  rw [List.append_nil, hu] at ht
  apply String.toList_inj.mp
  unfold scrubText cleanText network
  rw [(shows_iff r s).mpr hw]
  simp only [Bool.false_eq_true, ite_false]
  rw [addresses_none _ _ "" ' ' (by rw [ht]; exact hq) h1 h2, ht]; simp

/-- A message with nothing to hide in it is not changed. -/
theorem message_plain (r : Redact) (st : Nat) (m : String) (hw : ∀ w ∈ r.words, ¬ Within w.1 m)
    (hq : ∀ c ∈ m.toList, Quiet c) (hl : leaky m = false) (hb : ∃ c ∈ m.toList, space c = false)
    (h500 : m.utf8ByteSize ≤ 500) : scrubMessage r st m = m := by
  have hb' : Scrub.blank m = false := by
    obtain ⟨c, hc, hs⟩ := hb
    rw [Scrub.blank, String.all_bool_eq, Bool.eq_false_iff]; intro e
    rw [List.all_eq_true.mp e c hc] at hs; contradiction
  have hs : shows r m = false := (shows_iff r m).mpr hw
  unfold scrubMessage
  rw [hb', hl, text_plain r m hw hq]
  simp only [Bool.or_self, Bool.false_eq_true, ite_false, h500, ite_true, hs]

theorem string_plain (r : Redact) (s : String) (hw : ∀ w ∈ r.words, ¬ Within w.1 s) (hq : ∀ c ∈ s.toList, Quiet c)
    (hl : leaky s = false) : scrubString r s = s := by
  rw [string_eq, hl, text_plain r s hw hq]
  simp only [(shows_iff r s).mpr hw, Bool.false_eq_true, ite_false]

/-! ## Texts that read like the inside of a program -/

/-- Texts that only a program writes. -/
def phrases : List String := ["map[", "sqlstate", "sqlite", "pgx", "database is locked", "no such table",
  "constraint failed", "dial tcp", "dial udp", "connection refused", "connection reset", "broken pipe", "i/o timeout",
  "no such host", "context deadline exceeded", "panic:"]

theorem reads_of : ∀ (w t y : List Char), (∀ a ∈ w, a ≠ '#' ∧ a ≠ '%') → t.map fold = w ++ y → reads w t = true
  | [], _, _, _, _ => rfl
  | a :: w, [], y, _, h => by simp at h
  | a :: w, c :: t, y, hw, h => by
    rw [List.map_cons, List.cons_append] at h
    injection h with h1 h2
    have ha := hw a (by simp)
    rw [reads, reads_of w t y (fun b hb => hw b (by simp [hb])) h2, Bool.and_true, ite_eq_right (by simpa using ha.1),
      ite_eq_right (by simpa using ha.2), h1, beq_self_eq_true]

theorem leaky_of (c : Char) (w t : List Char) (hw : (leaks (fold c)).any (reads · t) = true) :
    ∀ (x : List Char) (prev : Char), leakyFrom prev (x ++ c :: t) = true
  | [], prev => by rw [List.nil_append, leakyFrom, hw]; rfl
  | d :: x, prev => by rw [List.cons_append, leakyFrom, leaky_of c w t hw x d]; simp

theorem phrase_leaks : ∀ p ∈ phrases, ∃ a w, p.toList = a :: w ∧ w ∈ leaks a ∧ ∀ b ∈ w, b ≠ '#' ∧ b ≠ '%' := by
  have key : ∀ p ∈ phrases, ∃ a w, chars p = a :: chars w ∧ (chars w) ∈ leaks a ∧ ∀ b ∈ chars w, b ≠ '#' ∧ b ≠ '%' := by
    simp only [phrases, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨'m', "ap[", by decide, by simp [leaks, chars_eq], by decide⟩
    · exact ⟨'s', "qlstate", by decide, by simp [leaks, chars_eq], by decide⟩
    · exact ⟨'s', "qlite", by decide, by simp [leaks, chars_eq], by decide⟩
    · exact ⟨'p', "gx", by decide, by simp [leaks, chars_eq], by decide⟩
    · exact ⟨'d', "atabase is locked", by decide, by simp [leaks, chars_eq], by decide⟩
    · exact ⟨'n', "o such table", by decide, by simp [leaks, chars_eq], by decide⟩
    · exact ⟨'c', "onstraint failed", by decide, by simp [leaks, chars_eq], by decide⟩
    · exact ⟨'d', "ial tcp", by decide, by simp [leaks, chars_eq], by decide⟩
    · exact ⟨'d', "ial udp", by decide, by simp [leaks, chars_eq], by decide⟩
    · exact ⟨'c', "onnection refused", by decide, by simp [leaks, chars_eq], by decide⟩
    · exact ⟨'c', "onnection reset", by decide, by simp [leaks, chars_eq], by decide⟩
    · exact ⟨'b', "roken pipe", by decide, by simp [leaks, chars_eq], by decide⟩
    · exact ⟨'i', "/o timeout", by decide, by simp [leaks, chars_eq], by decide⟩
    · exact ⟨'n', "o such host", by decide, by simp [leaks, chars_eq], by decide⟩
    · exact ⟨'c', "ontext deadline exceeded", by decide, by simp [leaks, chars_eq], by decide⟩
    · exact ⟨'p', "anic:", by decide, by simp [leaks, chars_eq], by decide⟩
  intro p hp
  obtain ⟨a, w, h1, h2, h3⟩ := key p hp
  exact ⟨a, chars w, by rw [← chars_eq]; exact h1, h2, h3⟩

/-- A text with one of the phrases in it, in letters of either case, is leaky. -/
theorem leaky_phrase (s p : String) (hp : p ∈ phrases) (h : ∃ x y, s.toList.map fold = x ++ p.toList ++ y) :
    leaky s = true := by
  obtain ⟨x, y, h⟩ := h
  obtain ⟨a, w, hw, hl, hn⟩ := phrase_leaks p hp
  rw [hw, List.append_assoc] at h
  obtain ⟨x', r, hs, hx, hr⟩ := List.map_eq_append_iff.mp h
  cases r with
  | nil => simp at hr
  | cons c t =>
    rw [List.map_cons, List.cons_append] at hr
    injection hr with h1 h2
    rw [leaky, hs]
    exact leaky_of c w t (List.any_eq_true.mpr ⟨w, by rw [h1]; exact hl, reads_of w t y hn h2⟩) x' ' '

/-! ## The words of a configuration -/

/-- `t` is `s` without the white space around it. -/
def Trimmed (s t : String) : Prop :=
  ∃ a b, s.toList = a ++ t.toList ++ b ∧ (∀ c ∈ a, space c) ∧ (∀ c ∈ b, space c) ∧
    (∀ c ∈ t.toList.head?, ¬ space c) ∧ ∀ c ∈ t.toList.getLast?, ¬ space c

theorem dropWhile_all (p : Char → Bool) :
    ∀ (a l : List Char), (∀ c ∈ a, p c = true) → (a ++ l).dropWhile p = l.dropWhile p
  | [], _, _ => rfl
  | c :: a, l, h => by
    rw [List.cons_append, List.dropWhile_cons_of_pos (h c (by simp))]
    exact dropWhile_all p a l fun c hc => h c (by simp [hc])

theorem dropWhile_head (p : Char → Bool) (l b : List Char) (hl : l ≠ []) (h : ∀ c ∈ l.head?, ¬ p c = true) :
    (l ++ b).dropWhile p = l ++ b := by
  cases l with
  | nil => exact absurd rfl hl
  | cons c l => exact List.dropWhile_cons_of_neg (h c rfl)

theorem trim_eq {s t : String} (h : Trimmed s t) (ht : t ≠ "") : trim s = t := by
  obtain ⟨a, b, hs, ha, hb, h1, h2⟩ := h
  have hne : t.toList ≠ [] := fun e => ht (String.toList_inj.mp (by simpa using e))
  apply String.toList_inj.mp
  rw [trim, String.toList_ofList, hs, List.append_assoc, dropWhile_all _ _ _ ha, dropWhile_head _ _ _ hne h1,
    List.reverse_append, dropWhile_all _ _ _ (fun c hc => hb c (List.mem_reverse.mp hc)),
    ← List.append_nil t.toList.reverse, dropWhile_head _ _ _ (by simpa using hne) (by simpa using h2)]
  simp

theorem once_mem (ws : List String) (w : String) : w ∈ once ws ↔ w ∈ ws := by
  have : ∀ (ws : List String) (seen : Std.HashSet String) (out : List String), (∀ x, seen.contains x = true ↔ x ∈ out) →
      (w ∈ (ws.foldl (fun (p : Std.HashSet String × List String) w =>
        if p.1.contains w then (p.1, p.2) else (p.1.insert w, w :: p.2)) (seen, out)).2 ↔ w ∈ out ∨ w ∈ ws) := by
    intro ws
    induction ws with
    | nil => intro seen out _; simp
    | cons x ws ih =>
      intro seen out hs
      rw [List.foldl_cons]
      split
      · next hc =>
        rw [ih _ _ hs]
        have hx : x ∈ out := (hs x).mp hc
        constructor
        · rintro (h | h)
          · exact .inl h
          · exact .inr (.tail _ h)
        · rintro (h | h)
          · exact .inl h
          · rcases List.mem_cons.mp h with rfl | h
            · exact .inl hx
            · exact .inr h
      · have hs' : ∀ y, (seen.insert x).contains y = true ↔ y ∈ x :: out := by
          intro y
          simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hs, List.mem_cons]
          constructor <;> rintro (h | h) <;> simp [h]
        rw [ih _ _ hs']
        simp only [List.mem_cons]
        constructor
        · rintro ((h | h) | h) <;> simp [h]
        · rintro (h | h | h) <;> simp [h]
  unfold once
  rw [List.mem_reverse]
  exact (this ws ∅ [] (by simp)).trans (by simp)

theorem contains_foldl (w : String) : ∀ (ws : List String) (s : Std.HashSet String),
    (ws.foldl (·.insert ·) s).contains w = true ↔ s.contains w = true ∨ w ∈ ws
  | [], s => by simp
  | x :: ws, s => by
    rw [List.foldl_cons, contains_foldl w ws, Std.HashSet.contains_insert]
    simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((h | h) | h) <;> simp [h]
    · rintro (h | h | h) <;> simp [h]

theorem head_dropWhile (p : Char → Bool) : ∀ (l : List Char), ∀ c ∈ (l.dropWhile p).head?, ¬ p c = true
  | [], c, h => by simp at h
  | d :: l, c, h => by
    rw [List.dropWhile_cons] at h
    split at h
    · exact head_dropWhile p l c h
    · simp at h; subst h; assumption

theorem mem_takeWhile (p : Char → Bool) : ∀ (l : List Char), ∀ c ∈ l.takeWhile p, p c = true
  | [], c, h => by simp at h
  | d :: l, c, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · assumption
      · exact mem_takeWhile p l c h
    · simp at h

theorem trimmed_trim (s : String) : Trimmed s (trim s) := by
  have h1 := List.takeWhile_append_dropWhile (p := space) (l := s.toList)
  have h2 := List.takeWhile_append_dropWhile (p := space) (l := (s.toList.dropWhile space).reverse)
  have hd := head_dropWhile space s.toList
  have hl := head_dropWhile space (s.toList.dropWhile space).reverse
  refine ⟨s.toList.takeWhile space, ((s.toList.dropWhile space).reverse.takeWhile space).reverse, ?_, ?_, ?_, ?_, ?_⟩
  · rw [trim, String.toList_ofList, List.append_assoc, ← List.reverse_append, h2, List.reverse_reverse, h1]
  · exact mem_takeWhile space _
  · intro c hc; exact mem_takeWhile space _ c (List.mem_reverse.mp hc)
  · intro c hc
    rw [trim, String.toList_ofList] at hc
    refine hd c ?_
    rw [← List.reverse_reverse (s.toList.dropWhile space), ← h2, List.reverse_append]
    cases h : ((s.toList.dropWhile space).reverse.dropWhile space).reverse with
    | nil => rw [h] at hc; simp at hc
    | cons d l => rw [h] at hc; exact hc
  · intro c hc
    rw [trim, String.toList_ofList, List.getLast?_reverse] at hc
    exact hl c hc

theorem long_mem (ws : List String) (t : String) : t ∈ (ws.map trim).filter (4 ≤ ·.utf8ByteSize) ↔
    4 ≤ t.utf8ByteSize ∧ ∃ s ∈ ws, Trimmed s t := by
  simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, h⟩; exact ⟨h, s, hs, trimmed_trim s⟩
  · rintro ⟨h, s, hs, ht⟩; exact ⟨⟨s, hs, trim_eq ht (by rintro rfl; simp at h)⟩, h⟩

/-- The hidden words: the secrets and the places of four bytes or more, without the white space around
them. One that is both is a secret. -/
theorem hidden (secrets places : List String) (t mark : String) : (t, mark) ∈ (redact secrets places).words ↔
    4 ≤ t.utf8ByteSize ∧ ((mark = "[redacted]" ∧ ∃ s ∈ secrets, Trimmed s t) ∨
      (mark = "[provider]" ∧ (∃ s ∈ places, Trimmed s t) ∧ ¬ ∃ s ∈ secrets, Trimmed s t)) := by
  have secret (w : String) : (((secrets.map trim).filter (4 ≤ ·.utf8ByteSize)).foldl (·.insert ·)
      (∅ : Std.HashSet String)).contains w = true ↔ 4 ≤ w.utf8ByteSize ∧ ∃ s ∈ secrets, Trimmed s w := by
    rw [contains_foldl, ← long_mem]; simp
  unfold redact
  simp only [List.mem_mergeSort, List.mem_map, once_mem, List.mem_append, long_mem, Prod.mk.injEq]
  constructor
  · rintro ⟨w, hw, rfl, rfl⟩
    split
    · next h => have h := (secret w).mp h; exact ⟨h.1, .inl ⟨rfl, h.2⟩⟩
    · next h =>
      rcases hw with hw | hw
      · exact ⟨hw.1, .inr ⟨rfl, hw.2, fun e => h ((secret w).mpr ⟨hw.1, e⟩)⟩⟩
      · exact absurd ((secret w).mpr hw) h
  · rintro ⟨h4, ⟨rfl, hs⟩ | ⟨rfl, hp, hs⟩⟩
    · exact ⟨t, .inr ⟨h4, hs⟩, rfl, ite_eq_left ((secret t).mpr ⟨h4, hs⟩)⟩
    · exact ⟨t, .inl ⟨h4, hp⟩, rfl, ite_eq_right fun e => hs ((secret t).mp e).2⟩

theorem longest (secrets places : List String) :
    (redact secrets places).words.Pairwise fun a b => b.1.utf8ByteSize ≤ a.1.utf8ByteSize := by
  unfold redact
  have := List.pairwise_mergeSort (le := fun a b : String × String => decide (b.1.utf8ByteSize ≤ a.1.utf8ByteSize))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
  exact (this _).imp fun h => by simpa using h

end Edge.Scrub
