import Spec
import Impl.Num
import Impl.Prim.Json
import Impl.Text
/-
Impl.Prim.Lenient: `Spec.Stream.Lenient.readJson` (the lenient reader of streamed tool-call
arguments) without a recursion that grows with the input:
- strings by `pStrS`, a loop that pushes onto the String it builds (`pStrS_eq`); the fuel of
  `pStr` is the length of the rest, computed once per string by the Spec and never here;
- digits split off once with `spanL` and valued by halves (`Impl.Num.val`), a number with a big
  exponent copied with a counted `take` (`numL_eq`: `numL = pNum`);
- values, arrays and objects by `run`, a machine whose every call is a tail call and whose frames
  (`LFr`) are kept on a list: `run_spec` says that it computes what `pVal`, `pItems` and `pMems`
  compute, fuel for fuel.
Contract: `readJsonR_eq : @readJsonR = @readJson`.
-/
namespace Spec.Stream.Lenient
open Json

theorem hex4_len {cs r : List Char} {u : Nat} (h : hex4 cs = some (u, r)) : cs.length = r.length + 4 := by
  unfold hex4 at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp
    · contradiction
  · contradiction

def pStrS (acc : String) : List Char → Option (String × List Char)
  | [] => none
  | '"' :: r => some (acc, r)
  | '\\' :: e :: r =>
    if e = 'u' then
      match h : hex4 r with
      | none => none
      | some (x, r') =>
        if 0xD800 ≤ x ∧ x < 0xDC00 then
          match hr : r' with
          | '\\' :: 'u' :: r'' =>
            match h2 : hex4 r'' with
            | some (y, r3) =>
              if 0xDC00 ≤ y ∧ y < 0xE000 then
                pStrS (acc.push (Char.ofNat (0x10000 + (x - 0xD800) * 1024 + (y - 0xDC00)))) r3
              else none
            | none => none
          | _ => none
        else pStrS (acc.push (Char.ofNat x)) r'
    else if e = '"' then pStrS (acc.push '"') r
    else if e = '\\' then pStrS (acc.push '\\') r
    else if e = '/' then pStrS (acc.push '/') r
    else if e = 'b' then pStrS (acc.push (Char.ofNat 8)) r
    else if e = 'f' then pStrS (acc.push (Char.ofNat 12)) r
    else if e = 'n' then pStrS (acc.push '\n') r
    else if e = 'r' then pStrS (acc.push '\r') r
    else if e = 't' then pStrS (acc.push '\t') r
    else none
  | c :: r => pStrS (acc.push c) r
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := hex4_len h; omega)
    | (have := hex4_len h; have := hex4_len h2; subst hr; simp only [List.length_cons] at *; omega)

theorem strOf_cons (acc : String) (c : Char) (s : List Char) :
    acc ++ strOf (c :: s) = acc.push c ++ strOf s := by
  rw [strOf_eq, strOf_eq, String.ofList_cons, String.push_eq_append, String.append_assoc]

theorem consFst_map (c : Char) (o : Option (List Char × List Char)) (acc : String) :
    (consFst c o).map (fun x => (acc ++ strOf x.1, x.2)) = o.map (fun x => (acc.push c ++ strOf x.1, x.2)) := by
  cases o with
  | none => rfl
  | some x => obtain ⟨s, r⟩ := x; simp only [consFst, Option.map_some, strOf_cons]

theorem pStrS_eq : ∀ (n : Nat) (acc : String) (r : List Char), r.length < n →
    pStrS acc r = (pStr n r).map (fun x => (acc ++ strOf x.1, x.2)) := by
  intro n
  induction n with
  | zero => intro acc r h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro acc r h
    rcases r with _ | ⟨c, r⟩
    · simp [pStrS, pStr]
    by_cases hq : c = '"'
    · subst hq
      simp [pStrS, pStr, strOf_eq]
    by_cases hb : c = '\\'
    · subst hb
      rcases r with _ | ⟨e, r⟩
      · cases n <;> simp [pStrS, pStr, consFst]
      · simp only [List.length_cons] at h
        rw [pStrS, pStr]
        by_cases hu : e = 'u'
        · subst hu
          simp only [ite_true]
          split
          · rename_i hx; simp [hx]
          · rename_i x r' hx
            simp only [hx]
            split
            · split
              · split
                · rename_i y r3 h2
                  simp only [h2]
                  split
                  · rw [consFst_map]
                    apply ih
                    have := hex4_len hx; have := hex4_len h2; simp only [List.length_cons] at *; omega
                  · rfl
                · rename_i h2; simp [h2]
              · split
                · rename_i hneg; exact (hneg _ _ rfl HEq.rfl).elim
                · rfl
            · rw [consFst_map]
              apply ih
              have := hex4_len hx; omega
        · simp only [hu, ite_false]
          have hr : r.length < n := by omega
          by_cases e1 : e = '"'
          · simp only [e1, ite_true, consFst_map]; exact ih _ _ hr
          simp only [e1, ite_false]
          by_cases e2 : e = '\\'
          · simp only [e2, ite_true, consFst_map]; exact ih _ _ hr
          simp only [e2, ite_false]
          by_cases e3 : e = '/'
          · simp only [e3, ite_true, consFst_map]; exact ih _ _ hr
          simp only [e3, ite_false]
          by_cases e4 : e = 'b'
          · simp only [e4, ite_true, consFst_map]; exact ih _ _ hr
          simp only [e4, ite_false]
          by_cases e5 : e = 'f'
          · simp only [e5, ite_true, consFst_map]; exact ih _ _ hr
          simp only [e5, ite_false]
          by_cases e6 : e = 'n'
          · simp only [e6, ite_true, consFst_map]; exact ih _ _ hr
          simp only [e6, ite_false]
          by_cases e7 : e = 'r'
          · simp only [e7, ite_true, consFst_map]; exact ih _ _ hr
          simp only [e7, ite_false]
          by_cases e8 : e = 't'
          · simp only [e8, ite_true, consFst_map]; exact ih _ _ hr
          simp only [e8, ite_false, Option.map_none]
    · have hr : r.length < n := by simp only [List.length_cons] at h; omega
      have e1 : pStrS acc (c :: r) = pStrS (acc.push c) r := by
        rw [pStrS] <;> (intros; simp_all)
      have e2 : pStr (n + 1) (c :: r) = consFst c (pStr n r) := by
        rw [pStr] <;> (intros; simp_all)
      rw [e1, e2, consFst_map]
      exact ih _ _ hr


/-! ## Digits and numbers -/

theorem h48 : '0'.toNat = 48 := rfl

theorem pDigits_eq : ∀ cs : List Char,
    pDigits cs = (Spec.Read.digitsVal (cs.takeWhile isDigit), (cs.takeWhile isDigit).length, cs.dropWhile isDigit)
  | [] => rfl
  | c :: r => by
    rw [pDigits]
    by_cases hc : isDigit c = true
    · rw [if_pos hc, pDigits_eq r]
      simp only [List.takeWhile_cons_of_pos hc, List.dropWhile_cons_of_pos hc, List.length_cons]
      rw [show c :: r.takeWhile isDigit = [c] ++ r.takeWhile isDigit from rfl, Impl.Num.digitsVal_append]
      simp only [Spec.Read.digitsVal, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add, h48]
      congr 1
      omega
    · rw [if_neg hc]
      simp [List.takeWhile_cons_of_neg hc, List.dropWhile_cons_of_neg hc, Spec.Read.digitsVal]

def spanL (acc : List Char) : List Char → List Char × List Char
  | c :: r => if isDigit c then spanL (c :: acc) r else (acc.reverse, c :: r)
  | [] => (acc.reverse, [])

theorem spanL_eq : ∀ (cs acc : List Char), spanL acc cs = (acc.reverse ++ cs.takeWhile isDigit, cs.dropWhile isDigit)
  | [], acc => by simp [spanL]
  | c :: r, acc => by
    rw [spanL]
    by_cases hc : isDigit c = true
    · rw [if_pos hc, spanL_eq r, List.takeWhile_cons_of_pos hc, List.dropWhile_cons_of_pos hc]; simp
    · rw [if_neg hc, List.takeWhile_cons_of_neg hc, List.dropWhile_cons_of_neg hc]; simp

/-- `pDigits`: the digits split off once, valued by halves. -/
def digitsL (cs : List Char) : Nat × Nat × List Char :=
  let sp := spanL [] cs
  (Impl.Num.val sp.1, sp.1.length, sp.2)

theorem digitsL_eq (cs : List Char) : digitsL cs = pDigits cs := by
  rw [digitsL, spanL_eq, pDigits_eq, Impl.Num.val_eq]; simp

theorem digitsL_fun : digitsL = pDigits := funext digitsL_eq

theorem digits_len (r : List Char) : r.length = (pDigits r).2.1 + (pDigits r).2.2.length := by
  rw [pDigits_eq]
  simp only
  rw [← List.length_append, List.takeWhile_append_dropWhile]

theorem pd_len (r : List Char) (k : Nat) : (pDigits r).2.1 + k + (pDigits r).2.2.length = r.length + k := by
  have := digits_len r; omega

def sgnOf (cs : List Char) : Bool × List Char :=
  match cs with
  | '-' :: r => (true, r)
  | r => (false, r)

def fracOf (d : List Char → Nat × Nat × List Char) (r1 : List Char) : Nat × Nat × List Char :=
  match r1 with
  | '.' :: r => d r
  | r => (0, 0, r)

def expOf (d : List Char → Nat × Nat × List Char) (r2 : List Char) : Bool × Nat × Nat × List Char :=
  match r2 with
  | 'e' :: '-' :: r => let (v, k, r') := d r; (true, v, k, r')
  | 'E' :: '-' :: r => let (v, k, r') := d r; (true, v, k, r')
  | 'e' :: '+' :: r => let (v, k, r') := d r; (false, v, k, r')
  | 'E' :: '+' :: r => let (v, k, r') := d r; (false, v, k, r')
  | 'e' :: r => let (v, k, r') := d r; (false, v, k, r')
  | 'E' :: r => let (v, k, r') := d r; (false, v, k, r')
  | r => (false, 0, 1, r)

def lenNeg (cs : List Char) : Nat := match cs with | '-' :: _ => 1 | _ => 0
def lenFrac (r1 : List Char) (k : Nat) : Nat := match r1 with | '.' :: _ => k + 1 | _ => 0
def lenExp (r2 : List Char) (k : Nat) : Nat :=
  match r2 with
  | 'e' :: '-' :: _ => k + 2
  | 'E' :: '-' :: _ => k + 2
  | 'e' :: '+' :: _ => k + 2
  | 'E' :: '+' :: _ => k + 2
  | 'e' :: _ => k + 1
  | 'E' :: _ => k + 1
  | _ => 0

/-- `pNum` with the digits read by `d`, and the text of a number with a big exponent counted
(`count`) or measured from the rest of the text. -/
def numG (d : List Char → Nat × Nat × List Char) (count : Bool) (cs : List Char) : Option (Json × List Char) :=
  let (neg, r0) := sgnOf cs
  let (iv, ik, r1) := d r0
  if ik = 0 then none else
  let (fv, fk, r2) := fracOf d r1
  let m : Nat := iv * 10 ^ fk + fv
  let (eneg, ev, ek, r3) := expOf d r2
  if ek = 0 then none else
  if Read.bigExponent ≤ ev then
    some (.numLit (strOf (cs.take
      (if count then lenNeg cs + ik + lenFrac r1 fk + lenExp r2 ek else cs.length - r3.length))), r3)
  else
  let (mm, ex) : Nat × Nat :=
    if eneg then (m, fk + ev)
    else if ev ≤ fk then (m, fk - ev) else (m * 10 ^ (ev - fk), 0)
  some (.num (if neg then -(Int.ofNat mm) else Int.ofNat mm) ex, r3)

theorem pNum_numG (cs : List Char) : pNum cs = numG pDigits false cs := rfl

theorem sgn_len (cs : List Char) : cs.length = lenNeg cs + (sgnOf cs).2.length := by
  unfold lenNeg sgnOf
  split <;> simp_all <;> omega

theorem frac_len (r1 : List Char) :
    r1.length = lenFrac r1 (fracOf pDigits r1).2.1 + (fracOf pDigits r1).2.2.length := by
  unfold lenFrac fracOf
  split
  · rename_i r
    have := digits_len r
    simp only [List.length_cons]
    omega
  · simp

theorem exp_len (r2 : List Char) :
    r2.length = lenExp r2 (expOf pDigits r2).2.2.1 + (expOf pDigits r2).2.2.2.length := by
  unfold lenExp expOf
  split <;> simp only [List.length_cons, pd_len] <;> omega

theorem numG_count (cs : List Char) : numG pDigits true cs = numG pDigits false cs := by
  unfold numG
  have h0 := sgn_len cs
  rcases hs : sgnOf cs with ⟨neg, r0⟩
  rw [hs] at h0
  simp only [] at h0 ⊢
  have h1 := digits_len r0
  rcases hd : pDigits r0 with ⟨iv, ik, r1⟩
  rw [hd] at h1
  simp only [] at h1 ⊢
  by_cases hik : ik = 0
  · simp [hik]
  simp only [hik, if_false]
  have h2 := frac_len r1
  rcases hf : fracOf pDigits r1 with ⟨fv, fk, r2⟩
  rw [hf] at h2
  simp only [] at h2 ⊢
  have h3 := exp_len r2
  rcases he : expOf pDigits r2 with ⟨eneg, ev, ek, r3⟩
  rw [he] at h3
  simp only [] at h3 ⊢
  by_cases hek : ek = 0
  · simp [hek]
  simp only [hek, if_false]
  by_cases hb : Read.bigExponent ≤ ev
  · simp only [hb, if_true]
    have : lenNeg cs + ik + lenFrac r1 fk + lenExp r2 ek = cs.length - r3.length := by omega
    rw [this]; simp
  · simp only [hb, if_false]

/-- `pNum`, the digits split off once and valued by halves, the text of a literal counted. -/
def numL (cs : List Char) : Option (Json × List Char) := numG digitsL true cs

theorem numL_eq (cs : List Char) : numL cs = pNum cs := by
  rw [numL, digitsL_fun, numG_count, pNum_numG]

theorem pNum_len {cs r : List Char} {v : Json} (h : pNum cs = some (v, r)) : r.length < cs.length := by
  rw [pNum_numG] at h
  unfold numG at h
  have h0 := sgn_len cs
  rcases hs : sgnOf cs with ⟨neg, r0⟩
  rw [hs] at h0 h
  simp only [] at h0 h
  have h1 := digits_len r0
  rcases hd : pDigits r0 with ⟨iv, ik, r1⟩
  rw [hd] at h1 h
  simp only [] at h1 h
  by_cases hik : ik = 0
  · simp [hik] at h
  simp only [hik, if_false] at h
  have h2 := frac_len r1
  rcases hf : fracOf pDigits r1 with ⟨fv, fk, r2⟩
  rw [hf] at h2 h
  simp only [] at h2 h
  have h3 := exp_len r2
  rcases he : expOf pDigits r2 with ⟨eneg, ev, ek, r3⟩
  rw [he] at h3 h
  simp only [] at h3 h
  by_cases hek : ek = 0
  · simp [hek] at h
  simp only [hek, if_false] at h
  have hr : r = r3 := by
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
  subst hr
  omega


/-! ## Length facts -/

theorem skipWs_len : ∀ r : List Char, (skipWs r).length ≤ r.length
  | [] => by simp [skipWs]
  | c :: r => by
    rw [skipWs]
    split
    · have := skipWs_len r; simp only [List.length_cons]; omega
    · simp

theorem pStrS_len (acc : String) (r : List Char) : ∀ s r', pStrS acc r = some (s, r') → r'.length < r.length := by
  fun_induction pStrS acc r <;> intro s0 r0 h0 <;> simp_all
  all_goals first
    | omega
    | (rename_i hy _ hx _; have := hex4_len hy; have := hex4_len hx; simp only [List.length_cons] at *; omega)
    | (rename_i hx _ _; have := hex4_len hx; omega)

theorem pStrS_nil (r : List Char) :
    pStrS "" r = (pStr (r.length + 1) r).map (fun x => (strOf x.1, x.2)) := by
  rw [pStrS_eq (r.length + 1) "" r (Nat.lt_succ_self _)]
  simp only [String.empty_append]

theorem numL_len {cs r : List Char} {v : Json} (h : numL cs = some (v, r)) : r.length < cs.length := by
  rw [numL_eq] at h; exact pNum_len h

/-! ## The machine -/

/-- What a value read at the head of the text is: complete (with the rest of the text), an array
or an object whose members follow, or nothing. -/
inductive Cls where
  | done (v : Json) (r : List Char)
  | arr (r : List Char)
  | obj (r : List Char)
  | fail

/-- `pVal`'s cases on the text after the white space, without the recursion. -/
def classify (x : List Char) : Cls :=
  match x with
  | 'n' :: 'u' :: 'l' :: 'l' :: r => .done .null r
  | 't' :: 'r' :: 'u' :: 'e' :: r => .done (.bool true) r
  | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => .done (.bool false) r
  | '"' :: r =>
    match pStrS "" r with
    | some (s, r') => .done (.str s) r'
    | none => .fail
  | '[' :: r =>
    match skipWs r with
    | ']' :: r' => .done (.arr .nil) r'
    | _ => .arr r
  | '{' :: r =>
    match skipWs r with
    | '}' :: r' => .done (.obj .nil) r'
    | _ => .obj r
  | c :: r =>
    match numL (c :: r) with
    | some (v, r') => .done v r'
    | none => .fail
  | [] => .fail

theorem skipWs_cons {r r' : List Char} {c : Char} (h : skipWs r = c :: r') : r'.length < r.length := by
  have := skipWs_len r; rw [h] at this; simp only [List.length_cons] at this; omega

theorem classify_done {x r : List Char} {v : Json} (h : classify x = .done v r) : r.length < x.length := by
  unfold classify at h
  split at h
  · cases h; simp only [List.length_cons]; omega
  · cases h; simp only [List.length_cons]; omega
  · cases h; simp only [List.length_cons]; omega
  · split at h
    · rename_i hs; cases h; have := pStrS_len _ _ _ _ hs; simp only [List.length_cons]; omega
    · contradiction
  · split at h
    · rename_i hs; cases h; have := skipWs_cons hs; simp only [List.length_cons]; omega
    · contradiction
  · split at h
    · rename_i hs; cases h; have := skipWs_cons hs; simp only [List.length_cons]; omega
    · contradiction
  · split at h
    · rename_i hs; cases h; exact numL_len hs
    · contradiction
  · contradiction

theorem classify_arr {x r : List Char} (h : classify x = .arr r) : r.length < x.length := by
  unfold classify at h
  split at h <;> (try contradiction)
  · split at h <;> (try contradiction)
  · split at h <;> (try contradiction)
    cases h; simp
  · split at h <;> (try contradiction)
  · split at h <;> (try contradiction)

theorem classify_obj {x r : List Char} (h : classify x = .obj r) : r.length < x.length := by
  unfold classify at h
  split at h <;> (try contradiction)
  · split at h <;> (try contradiction)
  · split at h <;> (try contradiction)
  · split at h <;> (try contradiction)
    cases h; simp
  · split at h <;> (try contradiction)

theorem pVal_cls (n : Nat) (cs : List Char) :
    pVal (n + 1) cs = match classify (skipWs cs) with
      | .done v r => some (v, r)
      | .arr r => (match pItems n r with | some (is, r') => some (.arr is, r') | none => none)
      | .obj r => (match pMems n r with | some (ms, r') => some (.obj ms, r') | none => none)
      | .fail => none := by
  rw [pVal]
  generalize skipWs cs = x
  unfold classify
  split
  · rfl
  · rfl
  · rfl
  · rename_i r
    simp only [pStrS_nil]
    cases pStr (r.length + 1) r with
    | none => rfl
    | some y => rfl
  · rename_i r
    simp only []
    generalize skipWs r = y
    cases y with
    | nil => rfl
    | cons c r' =>
      by_cases hc : c = ']'
      · subst hc; rfl
      · simp [hc]; rcases pItems n r with _ | ⟨_, _⟩ <;> rfl
  · rename_i r
    simp only []
    generalize skipWs r = y
    cases y with
    | nil => rfl
    | cons c r' =>
      by_cases hc : c = '}'
      · subst hc; rfl
      · simp [hc]; rcases pMems n r with _ | ⟨_, _⟩ <;> rfl
  · rename_i c r h1 h2 h3 h4 h5 h6
    simp only [numL_eq]
    split <;> rename_i heq <;> revert heq <;> generalize pNum (c :: r) = p <;> rcases p with _ | ⟨v, r'⟩ <;> simp
  · rfl

/-- A frame of the machine: an array or an object being read, with the fuel its spec function was
given, the members read so far (last first) and, for an object, the key of the member being read. -/
inductive LFr where
  | items (n : Nat) (acc : List Json)
  | mems (n : Nat) (k : String) (acc : List (String × Json))

/-- What the machine does next: read a value (`pVal n cs`), the rest of an array (`pItems n cs`),
the rest of an object (`pMems n cs`), or hand a value read to the frame on top. -/
inductive LMd where
  | val (n : Nat) (cs : List Char)
  | items (n : Nat) (cs : List Char) (acc : List Json)
  | mems (n : Nat) (cs : List Char) (acc : List (String × Json))
  | ret (v : Json) (r : List Char)

def LMd.size : LMd → Nat
  | .val _ cs => 3 * cs.length + 1
  | .items _ cs _ => 3 * cs.length + 2
  | .mems _ cs _ => 3 * cs.length + 2
  | .ret _ r => 3 * r.length

def revItems : List Json → Items → Items
  | [], t => t
  | v :: acc, t => revItems acc (.cons v t)

def revMems : List (String × Json) → Members → Members
  | [], t => t
  | (k, v) :: acc, t => revMems acc (.cons k v t)

/-- `pVal` with its recursion on an explicit stack of frames: every call is a tail call. -/
def run (stk : List LFr) (md : LMd) : Option (Json × List Char) :=
  match md with
  | .val 0 _ => none
  | .val (n + 1) cs =>
    match h : classify (skipWs cs) with
    | .done v r => run stk (.ret v r)
    | .arr r => run stk (.items n r [])
    | .obj r => run stk (.mems n r [])
    | .fail => none
  | .items 0 _ _ => none
  | .items (n + 1) cs acc => run (.items n acc :: stk) (.val n cs)
  | .mems 0 _ _ => none
  | .mems (n + 1) cs acc =>
    match hs : skipWs cs with
    | '"' :: r =>
      match h : pStrS "" r with
      | none => none
      | some (k, r1) =>
        match h1 : skipWs r1 with
        | ':' :: r2 => run (.mems n k acc :: stk) (.val n r2)
        | _ => none
    | _ => none
  | .ret v r =>
    match stk with
    | [] => some (v, r)
    | .items n acc :: stk =>
      match hs : skipWs r with
      | ',' :: r' => run stk (.items n r' (v :: acc))
      | ']' :: r' => run stk (.ret (.arr (revItems (v :: acc) .nil)) r')
      | _ => none
    | .mems n k acc :: stk =>
      match hs : skipWs r with
      | ',' :: r' => run stk (.mems n r' ((k, v) :: acc))
      | '}' :: r' => run stk (.ret (.obj (revMems ((k, v) :: acc) .nil)) r')
      | _ => none
termination_by md.size
decreasing_by
  all_goals simp only [LMd.size]
  all_goals first
    | omega
    | (have := classify_done h; have := skipWs_len cs; omega)
    | (have := classify_arr h; have := skipWs_len cs; omega)
    | (have := classify_obj h; have := skipWs_len cs; omega)
    | (have := skipWs_cons hs; have := pStrS_len _ _ _ _ h; have := skipWs_cons h1; omega)
    | (have := skipWs_cons hs; omega)

theorem run_ret_items (v : Json) (r : List Char) (n : Nat) (acc : List Json) (stk : List LFr) :
    run (.items n acc :: stk) (.ret v r) =
      match skipWs r with
      | ',' :: r' => run stk (.items n r' (v :: acc))
      | ']' :: r' => run stk (.ret (.arr (revItems (v :: acc) .nil)) r')
      | _ => none := by
  rw [run]
  split
  · rename_i r' h; simp only [h]
  · rename_i r' h; simp only [h]
  · rename_i h1 h2
    split
    · rename_i r' h'; exact absurd h' (h1 r')
    · rename_i r' h'; exact absurd h' (h2 r')
    · rfl

theorem run_ret_mems (v : Json) (r : List Char) (n : Nat) (k : String) (acc : List (String × Json)) (stk : List LFr) :
    run (.mems n k acc :: stk) (.ret v r) =
      match skipWs r with
      | ',' :: r' => run stk (.mems n r' ((k, v) :: acc))
      | '}' :: r' => run stk (.ret (.obj (revMems ((k, v) :: acc) .nil)) r')
      | _ => none := by
  rw [run]
  split
  · rename_i r' h; simp only [h]
  · rename_i r' h; simp only [h]
  · rename_i h1 h2
    split
    · rename_i r' h'; exact absurd h' (h1 r')
    · rename_i r' h'; exact absurd h' (h2 r')
    · rfl

theorem run_mems_succ (n : Nat) (cs : List Char) (acc : List (String × Json)) (stk : List LFr) :
    run stk (.mems (n + 1) cs acc) =
      match skipWs cs with
      | '"' :: r =>
        match pStrS "" r with
        | none => none
        | some (k, r1) =>
          match skipWs r1 with
          | ':' :: r2 => run (.mems n k acc :: stk) (.val n r2)
          | _ => none
      | _ => none := by
  rw [run]
  split
  · rename_i r hs
    simp only [hs]
    split
    · rename_i h; simp only [h]
    · rename_i k r1 h
      simp only [h]
      split
      · rename_i r2 h1; simp only [h1]
      · rename_i h1
        split
        · rename_i r2 h'; exact absurd h' (h1 r2)
        · rfl
  · rename_i h
    split
    · rename_i r h'; exact absurd h' (h r)
    · rfl

theorem run_val_succ (n : Nat) (cs : List Char) (stk : List LFr) :
    run stk (.val (n + 1) cs) =
      match classify (skipWs cs) with
      | .done v r => run stk (.ret v r)
      | .arr r => run stk (.items n r [])
      | .obj r => run stk (.mems n r [])
      | .fail => none := by
  rw [run]
  split <;> (rename_i h; simp only [h])

theorem run_spec : ∀ n : Nat,
    (∀ cs stk, run stk (.val n cs) =
      match pVal n cs with | none => none | some (v, r) => run stk (.ret v r)) ∧
    (∀ cs acc stk, run stk (.items n cs acc) =
      match pItems n cs with | none => none | some (t, r) => run stk (.ret (.arr (revItems acc t)) r)) ∧
    (∀ cs acc stk, run stk (.mems n cs acc) =
      match pMems n cs with | none => none | some (t, r) => run stk (.ret (.obj (revMems acc t)) r)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro cs stk; rw [run]; rfl
    · intro cs acc stk; rw [run]; rfl
    · intro cs acc stk; rw [run]; rfl
  | succ n ih =>
    obtain ⟨ihV, ihI, ihM⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro cs stk
      rw [run_val_succ, pVal_cls]
      cases classify (skipWs cs) with
      | done v r => rfl
      | arr r =>
        simp only []
        rw [ihI]
        cases pItems n r with
        | none => rfl
        | some x => obtain ⟨t, r'⟩ := x; rfl
      | obj r =>
        simp only []
        rw [ihM]
        cases pMems n r with
        | none => rfl
        | some x => obtain ⟨t, r'⟩ := x; rfl
      | fail => rfl
    · intro cs acc stk
      rw [run, ihV, pItems]
      cases pVal n cs with
      | none => rfl
      | some x =>
        obtain ⟨v, r⟩ := x
        simp only []
        rw [run_ret_items]
        generalize skipWs r = y
        rcases y with _ | ⟨c, r'⟩
        · rfl
        · by_cases h1 : c = ','
          · subst h1
            simp only []
            rw [ihI]
            cases pItems n r' with
            | none => rfl
            | some x => obtain ⟨t, r''⟩ := x; rfl
          · by_cases h2 : c = ']'
            · subst h2; rfl
            · simp [h1, h2]
    · intro cs acc stk
      rw [run_mems_succ, pMems]
      generalize skipWs cs = y
      rcases y with _ | ⟨c, r⟩
      · rfl
      · by_cases hq : c = '"'
        · subst hq
          simp only [pStrS_nil]
          cases pStr (r.length + 1) r with
          | none => rfl
          | some x =>
            obtain ⟨k, r1⟩ := x
            simp only [Option.map_some]
            generalize skipWs r1 = y1
            rcases y1 with _ | ⟨c1, r2⟩
            · rfl
            · by_cases hc : c1 = ':'
              · subst hc
                simp only []
                rw [ihV]
                cases pVal n r2 with
                | none => rfl
                | some x =>
                  obtain ⟨v, r3⟩ := x
                  simp only []
                  rw [run_ret_mems]
                  generalize skipWs r3 = y3
                  rcases y3 with _ | ⟨c3, r4⟩
                  · rfl
                  · by_cases h1 : c3 = ','
                    · subst h1
                      simp only []
                      rw [ihM]
                      cases pMems n r4 with
                      | none => rfl
                      | some x => obtain ⟨t, r5⟩ := x; rfl
                    · by_cases h2 : c3 = '}'
                      · subst h2; rfl
                      · simp [h1, h2]
              · simp [hc]
        · simp [hq]

theorem run_nil_ret (v : Json) (r : List Char) : run [] (.ret v r) = some (v, r) := by
  rw [run]

/-- `Lenient.readJson` on the machine, over the list of the text's characters. -/
def readJsonM (s : String) : Option Json :=
  let cs := charsR s
  match run [] (.val (cs.length + 1) cs) with
  | some (j, r) => if skipWs r = [] then some j else none
  | none => none

theorem readJsonM_eq (s : String) : readJsonM s = readJson s := by
  unfold readJsonM readJson
  simp only [charsR_eq]
  rw [(run_spec _).1]
  cases pVal ((chars s).length + 1) (chars s) with
  | none => rfl
  | some x => obtain ⟨j, r⟩ := x; simp only [run_nil_ret]

/-! ## A text the strict reader takes

The strict reader (`Impl.readJson`) works on positions of the text and makes no list of its
characters. What it reads, the lenient reader reads as the same value (`readJson_strict`), so the
machine is needed only for a text the strict reader refuses. -/

theorem skipWs_read : ∀ cs : List Char, skipWs cs = Spec.Read.skipWs cs
  | [] => rfl
  | c :: r => by
    have : (c = ' ' ∨ c = '\n' ∨ c = '\r' ∨ c = '\t') ↔ Spec.Read.isWs c = true := by
      simp only [Spec.Read.isWs, Bool.or_eq_true, beq_iff_eq]
      constructor
      · intro h; rcases h with h|h|h|h <;> subst h <;> decide
      · intro h; rcases h with ((h|h)|h)|h <;> subst h <;> decide
    simp only [skipWs, Spec.Read.skipWs]
    by_cases h : c = ' ' ∨ c = '\n' ∨ c = '\r' ∨ c = '\t'
    · rw [if_pos h, if_pos (this.mp h), skipWs_read r]
    · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]

theorem char_le {a b : Char} (h : a ≤ b) : a.toNat ≤ b.toNat := h

theorem hexDigit_val (c : Char) : Spec.Read.hexDigit c = hexVal c := by
  unfold Spec.Read.hexDigit hexVal
  have h0 : '0'.toNat = 48 := rfl
  have ha : 'a'.toNat = 97 := rfl
  have hA : 'A'.toNat = 65 := rfl
  split
  · rfl
  · split
    · rename_i h
      have := char_le h.1
      congr 1; omega
    · split
      · rename_i h
        have := char_le h.1
        congr 1; omega
      · rfl

theorem hex4_read (cs : List Char) : Spec.Read.hex4 cs = hex4 cs := by
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [Spec.Read.hex4, hex4, hexDigit_val]
    cases hexVal a <;> cases hexVal b <;> cases hexVal c <;> cases hexVal d <;> rfl

/-- The fuel a reading needs is what it reads. -/
theorem str_sub : ∀ (n : Nat) (cs s r : List Char), Spec.Read.string n cs = some (s, r) →
    r.length < cs.length ∧ ∀ k, cs.length - r.length ≤ k → pStr k cs = some (s, r) := by
  intro n
  induction n with
  | zero => intro cs s r h; simp [Spec.Read.string] at h
  | succ n ih =>
    intro cs s r h
    rcases cs with _ | ⟨c, t⟩
    · simp [Spec.Read.string] at h
    by_cases hq : c = '"'
    · subst hq
      simp only [Spec.Read.string, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp, fun k hk => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
      rw [pStr]
    by_cases hb : c = '\\'
    · subst hb
      rcases t with _ | ⟨e, t⟩
      · simp [Spec.Read.string] at h
      by_cases hu : e = 'u'
      · subst hu
        simp only [Spec.Read.string, Spec.Read.unicodeEscape, hex4_read] at h
        cases hx : hex4 t with
        | none => simp [hx] at h
        | some x =>
          obtain ⟨u, r1⟩ := x
          have l1 := hex4_len hx
          simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
          by_cases hs : 0xD800 ≤ u ∧ u < 0xDC00
          · simp only [hs, and_self, ite_true] at h
            split at h
            · rename_i r2
              cases hy : hex4 r2 with
              | none => simp [hy] at h
              | some y =>
                obtain ⟨l, r3⟩ := y
                have l2 := hex4_len hy
                simp only [hy, Option.bind_some] at h
                by_cases hl : 0xDC00 ≤ l ∧ l < 0xE000
                · simp only [hl, and_self, ite_true, Option.pure_def, Option.bind_some] at h
                  cases hz : Spec.Read.string n r3 with
                  | none => simp [hz] at h
                  | some z =>
                    obtain ⟨s', r'⟩ := z
                    simp only [hz, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    obtain ⟨g1, g2⟩ := ih _ _ _ hz
                    simp only [List.length_cons] at l1 ⊢
                    refine ⟨by omega, fun k hk => ?_⟩
                    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
                    rw [pStr]
                    simp only [ite_true, hx, hs, and_self, hy, hl]
                    rw [g2 k (by omega)]; rfl
                · simp [hl] at h
            · simp at h
          · simp only [hs, ite_false] at h
            by_cases hd : 0xDC00 ≤ u ∧ u < 0xE000
            · simp [hd] at h
            · simp only [hd, ite_false, Option.pure_def, Option.bind_some] at h
              cases hz : Spec.Read.string n r1 with
              | none => simp [hz] at h
              | some z =>
                obtain ⟨s', r'⟩ := z
                simp only [hz, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨g1, g2⟩ := ih _ _ _ hz
                simp only [List.length_cons]
                refine ⟨by omega, fun k hk => ?_⟩
                obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
                rw [pStr]
                simp only [ite_true, hx, hs, ite_false]
                rw [g2 k (by omega)]; rfl
      · have e1 : Spec.Read.string (n + 1) ('\\' :: e :: t)
            = (Spec.Read.escapeChar e).bind fun c => (Spec.Read.string n t).bind fun x => some (c :: x.1, x.2) := by
          rw [Spec.Read.string] <;> first | rfl | (intros; simp_all)
        rw [e1] at h
        cases he : Spec.Read.escapeChar e with
        | none => simp [he] at h
        | some c =>
          simp only [he, Option.bind_some] at h
          cases hz : Spec.Read.string n t with
          | none => simp [hz] at h
          | some z =>
            obtain ⟨s', r'⟩ := z
            simp only [hz, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨g1, g2⟩ := ih _ _ _ hz
            simp only [List.length_cons]
            refine ⟨by omega, fun k hk => ?_⟩
            obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
            rw [pStr]
            simp only [hu, ite_false, g2 k (by omega), consFst]
            unfold Spec.Read.escapeChar at he
            split at he <;> first
              | (simp at he; done)
              | (simp only [Option.some.injEq] at he; subst he; simp; done)
    · have e1 : Spec.Read.string (n + 1) (c :: t)
          = if c.toNat < 0x20 then none else (Spec.Read.string n t).bind fun x => some (c :: x.1, x.2) := by
        rw [Spec.Read.string] <;> first | rfl | (intros; simp_all)
      rw [e1] at h
      split at h
      · simp at h
      · cases hz : Spec.Read.string n t with
        | none => simp [hz] at h
        | some z =>
          obtain ⟨s', r'⟩ := z
          simp only [hz, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨g1, g2⟩ := ih _ _ _ hz
          simp only [List.length_cons]
          refine ⟨by omega, fun k hk => ?_⟩
          obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          have e2 : pStr (k + 1) (c :: t) = consFst c (pStr k t) := by
            rw [pStr] <;> (intros; simp_all)
          rw [e2, g2 k (by omega)]; rfl

/-! ## Numbers -/

theorem span_loop (p : Char → Bool) : ∀ (cs acc : List Char),
    List.span.loop p cs acc = (acc.reverse ++ cs.takeWhile p, cs.dropWhile p)
  | [], acc => by simp [List.span.loop]
  | c :: r, acc => by
    rw [List.span.loop]
    cases hc : p c with
    | true => simp only [span_loop p r, List.takeWhile_cons_of_pos hc, List.dropWhile_cons_of_pos hc]; simp
    | false => simp [hc]

theorem span_digits (cs : List Char) :
    cs.span Spec.Read.isDigit = (cs.takeWhile isDigit, cs.dropWhile isDigit) := by
  rw [List.span, span_loop]; rfl

theorem frac_read {r1 r2 f : List Char} (h : Spec.Read.fraction r1 = some (f, r2)) :
    fracOf pDigits r1 = (Spec.Read.digitsVal f, f.length, r2) := by
  unfold Spec.Read.fraction at h
  split at h
  · rename_i r
    simp only [span_digits] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [fracOf, pDigits_eq]
  · rename_i hne
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold fracOf
    split
    · rename_i r; exact (hne r rfl).elim
    · rfl

theorem exp_read {r2 r3 : List Char} {e : Int} (h : Spec.Read.exponent r2 = some (e, r3)) :
    ∃ eneg ev ek, expOf pDigits r2 = (eneg, ev, ek, r3) ∧ ek ≠ 0 ∧ e = if eneg then -(Int.ofNat ev) else Int.ofNat ev := by
  have key : ∀ (r : List Char) (sg : Int) (b : Bool), sg = (if b then -1 else 1) →
      (if (r.takeWhile isDigit) = [] then none
        else some (sg * (Spec.Read.digitsVal (r.takeWhile isDigit) : Int), r.dropWhile isDigit)) = some (e, r3) →
      ∃ ev ek, pDigits r = (ev, ek, r3) ∧ ek ≠ 0 ∧ e = if b then -(Int.ofNat ev) else Int.ofNat ev := by
    intro r sg b hsg hh
    split at hh
    · simp at hh
    · rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      refine ⟨_, _, pDigits_eq r, ?_, ?_⟩
      · intro h0; exact hne (List.eq_nil_of_length_eq_zero h0)
      · subst hsg; cases b <;> simp
  rcases r2 with _ | ⟨c, t⟩
  · simp only [Spec.Read.exponent, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨false, 0, 1, rfl, by decide, rfl⟩
  · unfold Spec.Read.exponent at h
    dsimp only at h
    by_cases hc : c = 'e' ∨ c = 'E'
    · rw [if_pos hc] at h
      rcases t with _ | ⟨d, t⟩
      · simp [span_digits] at h
      · by_cases hm : d = '-'
        · subst hm
          simp only [span_digits] at h
          obtain ⟨ev, ek, p1, p2, p3⟩ := key t (-1) true rfl h
          refine ⟨true, ev, ek, ?_, p2, p3⟩
          rcases hc with rfl | rfl <;> simp only [expOf, p1]
        · by_cases hp : d = '+'
          · subst hp
            simp only [span_digits] at h
            obtain ⟨ev, ek, p1, p2, p3⟩ := key t 1 false rfl h
            refine ⟨false, ev, ek, ?_, p2, p3⟩
            rcases hc with rfl | rfl <;> simp only [expOf, p1]
          · have h' : (if ((d :: t).takeWhile isDigit) = [] then none
                else some ((1 : Int) * (Spec.Read.digitsVal ((d :: t).takeWhile isDigit) : Int), (d :: t).dropWhile isDigit))
                = some (e, r3) := by
              rw [← h]
              split
              · rename_i heq; simp_all [span_digits]
              · rename_i heq; simp_all [span_digits]
            obtain ⟨ev, ek, p1, p2, p3⟩ := key (d :: t) 1 false rfl h'
            refine ⟨false, ev, ek, ?_, p2, p3⟩
            rcases hc with rfl | rfl
            · unfold expOf; split <;> simp_all
            · unfold expOf; split <;> simp_all
    · rw [if_neg hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨false, 0, 1, ?_, by decide, rfl⟩
      unfold expOf
      split <;> simp_all

/-- `Read.number` after its sign. -/
def numS (text : List Char) (sign : Int) (cs : List Char) : Option (Json × List Char) :=
  let (int, cs) := cs.span Spec.Read.isDigit
  if int = [] ∨ (2 ≤ int.length ∧ int.head? = some '0') then none
  else do
    let (frac, cs) ← Spec.Read.fraction cs
    let (e, cs) ← Spec.Read.exponent cs
    if Spec.Read.bigExponent ≤ e.natAbs then pure (.numLit (strOf (text.take (text.length - cs.length))), cs)
    else
      let m : Nat := Spec.Read.digitsVal (int ++ frac)
      let k : Int := e - frac.length
      if 0 ≤ k then pure (.num (sign * Int.ofNat (m * 10 ^ k.toNat)) 0, cs)
      else pure (.num (sign * Int.ofNat m) (-k).toNat, cs)

theorem number_numS (cs : List Char) :
    Spec.Read.number cs = numS cs (if (sgnOf cs).1 then -1 else 1) (sgnOf cs).2 := by
  rcases cs with _ | ⟨c, t⟩
  · rfl
  · by_cases hc : c = '-'
    · subst hc; rfl
    · have h1 : sgnOf (c :: t) = (false, c :: t) := by
        unfold sgnOf; split
        · rename_i heq; simp_all
        · rfl
      rw [h1]
      unfold Spec.Read.number numS
      split
      rename_i sign cs' heq
      split at heq
      · rename_i heq'; simp_all
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        rfl

theorem num_sub {cs r : List Char} {j : Json} (h : Spec.Read.number cs = some (j, r)) : pNum cs = some (j, r) := by
  rw [pNum_numG]
  rw [number_numS] at h
  unfold numS at h
  unfold numG
  rcases hs : sgnOf cs with ⟨neg, r0⟩
  simp only [hs, span_digits, pDigits_eq] at h ⊢
  split at h
  · simp at h
  · rename_i hne
    have h0 : (r0.takeWhile isDigit).length ≠ 0 := fun h0 => hne (Or.inl (List.eq_nil_of_length_eq_zero h0))
    rw [if_neg h0]
    cases hf : Spec.Read.fraction (r0.dropWhile isDigit) with
    | none => simp [hf] at h
    | some x =>
      obtain ⟨f, r2⟩ := x
      simp only [hf, Option.bind_eq_bind, Option.bind_some] at h
      have pf : pDigits = fun cs => (Spec.Read.digitsVal (cs.takeWhile isDigit), (cs.takeWhile isDigit).length, cs.dropWhile isDigit) :=
        funext pDigits_eq
      have f1 := frac_read hf
      cases he : Spec.Read.exponent r2 with
      | none => simp [he] at h
      | some y =>
        obtain ⟨e, r3⟩ := y
        simp only [he, Option.bind_some] at h
        obtain ⟨eneg, ev, ek, e1, e2, e3⟩ := exp_read he
        simp only [f1, e1, e2, ite_false]
        have hab : e.natAbs = ev := by subst e3; cases eneg <;> simp
        rw [hab] at h
        by_cases hb : Spec.Read.bigExponent ≤ ev
        · simp only [hb, ite_true, Option.pure_def] at h ⊢
          simpa using h
        · simp only [hb, ite_false, Impl.Num.digitsVal_append] at h ⊢
          rw [← h]
          generalize Spec.Read.digitsVal (r0.takeWhile isDigit) * 10 ^ f.length + Spec.Read.digitsVal f = m
          have sm : ∀ x : Nat, (if neg then (-1 : Int) else 1) * Int.ofNat x = if neg then -(Int.ofNat x) else Int.ofNat x := by
            intro x; cases neg <;> simp
          simp only [sm]
          subst e3
          have hev : Int.ofNat ev = (ev : Int) := rfl
          cases eneg
          · simp only [Bool.false_eq_true, ite_false]
            by_cases hle : ev ≤ f.length
            · simp only [hle, ite_true]
              by_cases heq : ev = f.length
              · subst heq; simp
              · have hk : ¬ (0 : Int) ≤ Int.ofNat ev - (f.length : Int) := by rw [hev]; omega
                rw [if_neg hk]
                simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq, and_true, Json.num.injEq, true_and]
                rw [hev]; omega
            · simp only [hle, ite_false]
              have hk : (0 : Int) ≤ Int.ofNat ev - (f.length : Int) := by rw [hev]; omega
              rw [if_pos hk]
              have : (Int.ofNat ev - (f.length : Int)).toNat = ev - f.length := by rw [hev]; omega
              rw [this]; rfl
          · simp only [ite_true]
            by_cases hz : ev = 0 ∧ f.length = 0
            · obtain ⟨rfl, hz2⟩ := hz
              simp [hz2]
            · have hk : ¬ (0 : Int) ≤ -Int.ofNat ev - (f.length : Int) := by rw [hev]; omega
              rw [if_neg hk]
              simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq, and_true, Json.num.injEq, true_and]
              rw [hev]; omega

/-! ## Values -/

theorem skipWs_le : ∀ cs : List Char, (skipWs cs).length ≤ cs.length
  | [] => Nat.le_refl _
  | c :: r => by
    rw [skipWs]; split
    · have := skipWs_le r; simp only [List.length_cons]; omega
    · exact Nat.le_refl _

theorem val_sub : ∀ n : Nat,
    (∀ (cs : List Char) (j : Json) (r : List Char), Spec.Read.value n cs = some (j, r) →
      r.length < cs.length ∧ ∀ k, cs.length - r.length ≤ k → pVal k cs = some (j, r)) ∧
    (∀ (cs : List Char) (is : Json.Items) (r : List Char), Spec.Read.items n cs = some (is, r) →
      r.length < cs.length ∧ ∀ k, cs.length - r.length ≤ k → pItems k cs = some (is, r)) ∧
    (∀ (cs : List Char) (ms : Json.Members) (r : List Char), Spec.Read.members n cs = some (ms, r) →
      r.length < cs.length ∧ ∀ k, cs.length - r.length ≤ k → pMems k cs = some (ms, r)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun cs j r h => ?_, fun cs j r h => ?_, fun cs j r h => ?_⟩
    · simp [Spec.Read.value] at h
    · simp [Spec.Read.items] at h
    · simp [Spec.Read.members] at h
  | succ n ih =>
    obtain ⟨ihV, ihI, ihM⟩ := ih
    refine ⟨fun cs j r h => ?_, fun cs is r h => ?_, fun cs ms r h => ?_⟩
    · have ls := skipWs_le cs
      rw [Spec.Read.value, ← skipWs_read] at h
      split at h
      · rename_i t hw
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [hw] at ls; simp only [List.length_cons] at ls
        refine ⟨by omega, fun k hk => ?_⟩
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [pVal, hw]; rfl
      · rename_i t hw
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [hw] at ls; simp only [List.length_cons] at ls
        refine ⟨by omega, fun k hk => ?_⟩
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [pVal, hw]; rfl
      · rename_i t hw
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [hw] at ls; simp only [List.length_cons] at ls
        refine ⟨by omega, fun k hk => ?_⟩
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [pVal, hw]; rfl
      · rename_i t hw
        cases hz : Spec.Read.string t.length t with
        | none => simp [hz] at h
        | some z =>
          obtain ⟨s, r'⟩ := z
          simp only [hz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨g1, g2⟩ := str_sub _ _ _ _ hz
          rw [hw] at ls; simp only [List.length_cons] at ls
          refine ⟨by omega, fun k hk => ?_⟩
          obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          rw [pVal, hw]; simp only [g2 (t.length + 1) (by omega)]
      · rename_i t hw
        rw [hw] at ls; simp only [List.length_cons] at ls
        have lt := skipWs_le t
        rw [← skipWs_read] at h
        split at h
        · rename_i t' hw'
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          rw [hw'] at lt; simp only [List.length_cons] at lt
          refine ⟨by omega, fun k hk => ?_⟩
          obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          rw [pVal, hw]; simp only [hw']
        · rename_i hne
          cases hz : Spec.Read.items n t with
          | none => simp [hz] at h
          | some z =>
            obtain ⟨s, r'⟩ := z
            simp only [hz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            obtain ⟨g1, g2⟩ := ihI _ _ _ hz
            refine ⟨by omega, fun k hk => ?_⟩
            obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
            rw [pVal, hw]; simp only [g2 k (by omega)]
      · rename_i t hw
        rw [hw] at ls; simp only [List.length_cons] at ls
        have lt := skipWs_le t
        rw [← skipWs_read] at h
        split at h
        · rename_i t' hw'
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          rw [hw'] at lt; simp only [List.length_cons] at lt
          refine ⟨by omega, fun k hk => ?_⟩
          obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          rw [pVal, hw]; simp only [hw']
        · rename_i hne
          cases hz : Spec.Read.members n t with
          | none => simp [hz] at h
          | some z =>
            obtain ⟨s, r'⟩ := z
            simp only [hz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            obtain ⟨g1, g2⟩ := ihM _ _ _ hz
            refine ⟨by omega, fun k hk => ?_⟩
            obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
            rw [pVal, hw]; simp only [g2 k (by omega)]
      · rename_i h1 h2 h3 h4 h5 h6
        have hp := num_sub h
        have ln := pNum_len hp
        refine ⟨by omega, fun k hk => ?_⟩
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [pVal]
        split
        · rename_i hw; exact (h1 _ hw).elim
        · rename_i hw; exact (h2 _ hw).elim
        · rename_i hw; exact (h3 _ hw).elim
        · rename_i hw; exact (h4 _ hw).elim
        · rename_i hw; exact (h5 _ hw).elim
        · rename_i hw; exact (h6 _ hw).elim
        · rename_i hw; rw [← hw]; exact hp
        · rename_i hw; rw [hw] at ln; simp at ln
    · rw [Spec.Read.items] at h
      cases hv : Spec.Read.value n cs with
      | none => simp [hv] at h
      | some x =>
        obtain ⟨v, r1⟩ := x
        obtain ⟨g1, g2⟩ := ihV _ _ _ hv
        have l1 := skipWs_le r1
        simp only [hv, Option.bind_eq_bind, Option.bind_some, ← skipWs_read] at h
        split at h
        · rename_i t hw
          rw [hw] at l1; simp only [List.length_cons] at l1
          cases hi : Spec.Read.items n t with
          | none => simp [hi] at h
          | some y =>
            obtain ⟨is', r2⟩ := y
            simp only [hi, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨f1, f2⟩ := ihI _ _ _ hi
            refine ⟨by omega, fun k hk => ?_⟩
            obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
            rw [pItems, g2 k (by omega)]; simp only [hw]; rw [f2 k (by omega)]
        · rename_i t hw
          rw [hw] at l1; simp only [List.length_cons] at l1
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by omega, fun k hk => ?_⟩
          obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          rw [pItems, g2 k (by omega)]; simp only [hw]
        · simp at h
    · have l0 := skipWs_le cs
      rw [Spec.Read.members, ← skipWs_read] at h
      split at h
      · rename_i t hw0
        rw [hw0] at l0; simp only [List.length_cons] at l0
        cases hs : Spec.Read.string t.length t with
        | none => simp [hs] at h
        | some x =>
          obtain ⟨key, r1⟩ := x
          obtain ⟨s1, s2⟩ := str_sub _ _ _ _ hs
          have l1 := skipWs_le r1
          simp only [hs, Option.bind_eq_bind, Option.bind_some, ← skipWs_read] at h
          split at h
          · rename_i r2 hw1
            rw [hw1] at l1; simp only [List.length_cons] at l1
            cases hv : Spec.Read.value n r2 with
            | none => simp [hv] at h
            | some y =>
              obtain ⟨v, r3⟩ := y
              obtain ⟨g1, g2⟩ := ihV _ _ _ hv
              have l3 := skipWs_le r3
              simp only [hv, Option.bind_some] at h
              split at h
              · rename_i r4 hw3
                rw [hw3] at l3; simp only [List.length_cons] at l3
                cases hm : Spec.Read.members n r4 with
                | none => simp [hm] at h
                | some z =>
                  obtain ⟨ms', r5⟩ := z
                  simp only [hm, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨f1, f2⟩ := ihM _ _ _ hm
                  refine ⟨by omega, fun k hk => ?_⟩
                  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
                  rw [pMems, hw0]; simp only [s2 (t.length + 1) (by omega), hw1, g2 k (by omega), hw3, f2 k (by omega)]
              · rename_i r4 hw3
                rw [hw3] at l3; simp only [List.length_cons] at l3
                simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                refine ⟨by omega, fun k hk => ?_⟩
                obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
                rw [pMems, hw0]; simp only [s2 (t.length + 1) (by omega), hw1, g2 k (by omega), hw3]
              · simp at h
          · simp at h
      · simp at h

/-- A text the strict reader reads, the lenient reader reads as the same value. -/
theorem readJson_strict {s : String} {j : Json} (h : Spec.readJson s = some j) : readJson s = some j := by
  unfold Spec.readJson Spec.readChars at h
  unfold readJson
  cases hv : Spec.Read.value (2 * (chars s).length + 2) (chars s) with
  | none => simp [hv] at h
  | some x =>
    obtain ⟨v, r⟩ := x
    obtain ⟨g1, g2⟩ := (val_sub _).1 _ _ _ hv
    simp only [hv, Option.bind_eq_bind, Option.bind_some, ← skipWs_read] at h
    simp only [g2 ((chars s).length + 1) (by omega)]
    split at h
    · rename_i hw; simp only [hw, ite_true]; simpa using h
    · simp at h

/-- `Lenient.readJson`: by the strict reader when it takes the text, else on the machine. -/
def readJsonR (s : String) : Option Json :=
  match Impl.readJson s with
  | some j => some j
  | none => readJsonM s

theorem readJsonR_apply (s : String) : readJsonR s = readJson s := by
  unfold readJsonR
  cases h : Impl.readJson s with
  | none => exact readJsonM_eq s
  | some j => rw [Impl.readJson_eq] at h; exact (readJson_strict h).symm

theorem readJsonR_eq : @readJsonR = @readJson := funext readJsonR_apply

/-! ## Arguments that cannot be an object -/

theorem pVal_arr (n : Nat) (cs r : List Char) (hs : skipWs cs = '[' :: r) :
    ((pVal n cs).map (·.1)).bind members? = none := by
  cases n with
  | zero => simp [pVal]
  | succ n =>
    rw [pVal, hs]
    simp only
    split
    · rfl
    · split <;> rfl

theorem readJson_arr (s : String) (r : List Char) (hs : Spec.Read.skipWs s.toList = '[' :: r) :
    (readJson s).bind members? = none := by
  have h := pVal_arr (s.toList.length + 1) s.toList r (by rw [skipWs_read]; exact hs)
  unfold readJson
  simp only [chars_eq]
  revert h
  cases pVal (s.toList.length + 1) s.toList with
  | none => intro _; rfl
  | some x =>
    intro h
    obtain ⟨j, r'⟩ := x
    simp only [Option.map_some, Option.bind_some] at h
    simp only
    split <;> simp [h]

/-- `(readJson s).bind members?` with the arguments that begin with `[` (after white space) read as
none at once: an array is no object (`readObjR_eq`), so no list of their characters and no tree of
them is made. -/
def readObjR (s : String) : Option Json.Members :=
  let p := Impl.Text.P.skipWs s.startPos
  if h : p = s.endPos then (readJsonR s).bind members?
  else if p.get h = '[' then none else (readJsonR s).bind members?

theorem readObjR_eq (s : String) : readObjR s = (readJson s).bind members? := by
  unfold readObjR
  simp only [readJsonR_eq]
  split
  · rfl
  · rename_i h
    split
    · rename_i hc
      have h1 := Impl.Text.P.skipWs_rest (s := s) s.startPos
      rw [Impl.Text.P.rest_start, Impl.Text.P.rest_next _ h, hc] at h1
      exact (readJson_arr s _ h1.symm).symm
    · rfl

end Spec.Stream.Lenient

