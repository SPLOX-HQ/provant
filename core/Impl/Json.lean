import Spec
import Impl.Num
/-
Impl.Json: the compact text of a value written by appending to a String, instead of a List Char
built with `++` and turned into a String. `compactB` (by the recursive `goJ`) is the reference;
`compactL` is the loop the program runs: the values and the rests of arrays and objects left to
print are a list on the heap, so the stack depth does not grow with the nesting. Contract:
`compactB_eq`, `compactL_eq` (`compactL j = Spec.Json.compact j`).
-/
namespace Impl.Json
open Spec

/-- One character of a string literal, appended: the common case pushed directly. -/
def escapeB (acc : String) (c : Char) : String :=
  if 32 ≤ c.toNat ∧ c ≠ '"' ∧ c ≠ '\\' then acc.push c else acc ++ String.ofList (Json.escape c)

/-- A character written as itself in a string literal. -/
def plain (c : Char) : Bool := decide (32 ≤ c.toNat ∧ c ≠ '"' ∧ c ≠ '\\')

/-- A string literal, appended: a string with nothing to escape is copied whole. -/
def quoteB (acc : String) (s : String) : String :=
  if s.all plain then ((acc.push '"') ++ s).push '"'
  else (s.foldl escapeB (acc.push '"')).push '"'

/-- `Json.litDigits` with the count carried (a loop). -/
def litDigitsA : Nat → List Char → Nat × List Char
  | n, c :: r => if '0' ≤ c ∧ c ≤ '9' then litDigitsA (n + 1) r else (n, c :: r)
  | n, [] => (n, [])

theorem litDigitsA_eq : ∀ (cs : List Char) (n : Nat),
    litDigitsA n cs = ((Json.litDigits cs).1 + n, (Json.litDigits cs).2)
  | [], n => by simp [litDigitsA, Json.litDigits]
  | c :: r, n => by
    by_cases h : '0' ≤ c ∧ c ≤ '9'
    · rw [litDigitsA, if_pos h, litDigitsA_eq r (n + 1), Json.litDigits, if_pos h]
      simp only [Prod.mk.injEq, and_true]; omega
    · rw [litDigitsA, if_neg h, Json.litDigits, if_neg h]; simp

/-- `Json.litFrac` on `litDigitsA`. -/
def litFracA : List Char → List Char
  | '.' :: r => (litDigitsA 0 r).2
  | r => r

theorem litFracA_eq (r : List Char) : litFracA r = Json.litFrac r := by
  unfold litFracA Json.litFrac; split <;> simp [litDigitsA_eq]

/-- `Json.litExp` on `litDigitsA`. -/
def litExpA : List Char → Nat × List Char
  | 'e' :: '-' :: r => litDigitsA 0 r
  | 'E' :: '-' :: r => litDigitsA 0 r
  | 'e' :: '+' :: r => litDigitsA 0 r
  | 'E' :: '+' :: r => litDigitsA 0 r
  | 'e' :: r => litDigitsA 0 r
  | 'E' :: r => litDigitsA 0 r
  | r => (1, r)

theorem litExpA_eq (r : List Char) : litExpA r = Json.litExp r := by
  unfold litExpA Json.litExp; split <;> simp [litDigitsA_eq]

/-- `Json.litEnd` on `litDigitsA`. -/
def litEndA (cs : List Char) : Option (List Char) :=
  let r0 := Json.litSign cs
  if (litDigitsA 0 r0).1 = 0 then none else
  let r2 := litFracA (litDigitsA 0 r0).2
  if (litExpA r2).1 = 0 then none else some (litExpA r2).2

theorem litEndA_eq (cs : List Char) : litEndA cs = Json.litEnd cs := by
  simp only [litEndA, Json.litEnd, litFracA_eq, litExpA_eq, litDigitsA_eq, Nat.add_zero]

/-- The text of a `numLit`, as `Json.litText` writes it. -/
def litS (s : String) : String :=
  if s.toList.all Json.litChar && litEndA s.toList == some [] then s else "0"

theorem litS_toList (s : String) : (litS s).toList = Json.litText s := by
  unfold litS Json.litText
  rw [chars_eq, litEndA_eq]
  split <;> rfl

mutual
def goJ (acc : String) : Json → String
  | .null => acc ++ "null"
  | .bool b => acc ++ (if b then "true" else "false")
  | .num m e => acc ++ String.ofList (Json.numText m e)
  | .numLit s => acc ++ litS s
  | .str s => quoteB acc s
  | .arr is => goI (acc.push '[') true is
  | .obj ms => goM (acc.push '{') true ms
def goI (acc : String) (first : Bool) : Json.Items → String
  | .nil => acc.push ']'
  | .cons h t => goI (goJ (if first then acc else acc.push ',') h) false t
def goM (acc : String) (first : Bool) : Json.Members → String
  | .nil => acc.push '}'
  | .cons k v t => goM (goJ ((quoteB (if first then acc else acc.push ',') k).push ':') v) false t
end

def compactB (j : Json) : String := goJ "" j

theorem escapeB_toList (acc : String) (c : Char) :
    (escapeB acc c).toList = acc.toList ++ Json.escape c := by
  unfold escapeB
  split
  · next h =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [String.toList_push]
    congr 1
    have h4 : ¬ c.toNat < 32 := Nat.not_lt.mpr h1
    have h5 : c ≠ '\n' := by intro e; subst e; simp at h1
    have h6 : c ≠ '\r' := by intro e; subst e; simp at h1
    have h7 : c ≠ '\t' := by intro e; subst e; simp at h1
    have h8 : c.toNat ≠ 8 := by omega
    have h9 : c.toNat ≠ 12 := by omega
    simp [Json.escape, h2, h3, h4, h5, h6, h7, h8, h9]
  · rw [String.toList_append, String.toList_ofList]

theorem foldl_escapeB (l : List Char) (acc : String) :
    (l.foldl escapeB acc).toList = acc.toList ++ l.flatMap Json.escape := by
  induction l generalizing acc with
  | nil => simp
  | cons c t ih => simp [List.foldl, ih, escapeB_toList, List.append_assoc]

theorem escape_plain (c : Char) (h : plain c = true) : Json.escape c = [c] := by
  have := escapeB_toList "" c
  simp only [escapeB, plain, decide_eq_true_eq] at h this
  rw [if_pos h] at this
  simpa [String.toList_push] using this.symm

theorem flatMap_plain (l : List Char) (h : l.all plain = true) : l.flatMap Json.escape = l := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [List.flatMap_cons, escape_plain c h.1, ih h.2]

theorem quoteB_toList (acc s : String) : (quoteB acc s).toList = acc.toList ++ Json.quote s := by
  unfold quoteB
  split
  · next h =>
    rw [String.all_bool_eq] at h
    simp [Json.quote, chars_eq, flatMap_plain _ h, String.toList_push, String.toList_append,
      List.append_assoc]
  · simp [Json.quote, chars_eq, String.foldl_eq_foldl_toList, foldl_escapeB, String.toList_push,
      List.append_assoc]

theorem sep_toList (acc : String) (first : Bool) :
    (if first then acc else acc.push ',').toList = acc.toList ++ (if first then [] else [',']) := by
  cases first <;> simp [String.toList_push]

mutual
theorem goJ_toList (acc : String) : ∀ j : Json, (goJ acc j).toList = acc.toList ++ Json.text j
  | .null => by simp [goJ, Json.text, String.toList_append]
  | .bool b => by cases b <;> simp [goJ, Json.text, String.toList_append]
  | .num m e => by simp [goJ, Json.text, String.toList_append, String.toList_ofList]
  | .numLit s => by simp [goJ, Json.text, String.toList_append, litS_toList]
  | .str s => by simp [goJ, Json.text, quoteB_toList]
  | .arr is => by
    rw [goJ, Json.text, goI_toList, String.toList_push]; simp
  | .obj ms => by
    rw [goJ, Json.text, goM_toList, String.toList_push]; simp
theorem goI_toList (acc : String) (first : Bool) :
    ∀ is : Json.Items, (goI acc first is).toList = acc.toList ++ Json.textItems first is
  | .nil => by simp [goI, Json.textItems, String.toList_push]
  | .cons h t => by
    rw [goI, Json.textItems, goI_toList, goJ_toList, sep_toList]; simp [List.append_assoc]
theorem goM_toList (acc : String) (first : Bool) :
    ∀ ms : Json.Members, (goM acc first ms).toList = acc.toList ++ Json.textMembers first ms
  | .nil => by simp [goM, Json.textMembers, String.toList_push]
  | .cons k v t => by
    rw [goM, Json.textMembers, goM_toList, goJ_toList, String.toList_push, quoteB_toList, sep_toList]
    simp [List.append_assoc]
end

theorem compactB_eq (j : Json) : compactB j = j.compact := by
  apply String.ext
  rw [compactB, goJ_toList, Json.compact, strOf_eq, String.toList_ofList]; simp

/-- What is left to print: a value, or the rest of an array or of an object. -/
inductive Task where
  | val (j : Json)
  | items (first : Bool) (is : Json.Items)
  | members (first : Bool) (ms : Json.Members)

def Task.text : Task → List Char
  | .val j => Json.text j
  | .items f is => Json.textItems f is
  | .members f ms => Json.textMembers f ms

noncomputable def Task.size : Task → Nat
  | .val j => sizeOf j
  | .items _ is => sizeOf is
  | .members _ ms => sizeOf ms

noncomputable def tasksSize : List Task → Nat
  | [] => 0
  | t :: ts => t.size + tasksSize ts

/-- The printer as a loop: the tasks left are a list on the heap. -/
def run (acc : String) : List Task → String
  | [] => acc
  | .val .null :: ts => run (acc ++ "null") ts
  | .val (.bool b) :: ts => run (acc ++ (if b then "true" else "false")) ts
  | .val (.num m e) :: ts => run (acc ++ String.ofList (Impl.Num.numText m e)) ts
  | .val (.numLit s) :: ts => run (acc ++ litS s) ts
  | .val (.str s) :: ts => run (quoteB acc s) ts
  | .val (.arr is) :: ts => run (acc.push '[') (.items true is :: ts)
  | .val (.obj ms) :: ts => run (acc.push '{') (.members true ms :: ts)
  | .items _ .nil :: ts => run (acc.push ']') ts
  | .items first (.cons h t) :: ts => run (if first then acc else acc.push ',') (.val h :: .items false t :: ts)
  | .members _ .nil :: ts => run (acc.push '}') ts
  | .members first (.cons k v t) :: ts =>
    run ((quoteB (if first then acc else acc.push ',') k).push ':') (.val v :: .members false t :: ts)
termination_by ts => tasksSize ts
decreasing_by
  all_goals simp only [tasksSize, Task.size, Json.arr.sizeOf_spec, Json.obj.sizeOf_spec,
    Json.Items.cons.sizeOf_spec, Json.Members.cons.sizeOf_spec, Json.Items.nil.sizeOf_spec,
    Json.Members.nil.sizeOf_spec, Json.null.sizeOf_spec, Json.bool.sizeOf_spec, Json.num.sizeOf_spec,
    Json.numLit.sizeOf_spec, Json.str.sizeOf_spec]
  all_goals omega

theorem run_toList (acc : String) (ts : List Task) :
    (run acc ts).toList = acc.toList ++ ts.flatMap Task.text := by
  induction acc, ts using run.induct with
  | case1 acc => simp [run]
  | case2 acc ts ih => rw [run, ih]; simp [Task.text, Json.text]
  | case3 acc b ts ih => rw [run]; simp only [dite_eq_ite] at ih; rw [ih]; cases b <;> simp [Task.text, Json.text]
  | case4 acc m e ts ih =>
    rw [run, ih]; simp [Task.text, Json.text, String.toList_ofList, Impl.Num.numText_eq]
  | case5 acc s ts ih => rw [run, ih]; simp [Task.text, Json.text, litS_toList]
  | case6 acc s ts ih => rw [run, ih, quoteB_toList]; simp [Task.text, Json.text]
  | case7 acc is ts ih => rw [run, ih]; simp [Task.text, Json.text]
  | case8 acc ms ts ih => rw [run, ih]; simp [Task.text, Json.text]
  | case9 acc first ts ih => rw [run, ih]; simp [Task.text, Json.textItems]
  | case10 acc first h t ts ih =>
    rw [run]; simp only [dite_eq_ite] at ih; rw [ih]; cases first <;> simp [Task.text, Json.textItems]
  | case11 acc first ts ih => rw [run, ih]; simp [Task.text, Json.textMembers]
  | case12 acc first k v t ts ih =>
    rw [run]; simp only [dite_eq_ite] at ih; rw [ih, String.toList_push, quoteB_toList]
    cases first <;> simp [Task.text, Json.textMembers]

/-- The compact text of a value, by the loop. -/
def compactL (j : Json) : String := run "" [.val j]

theorem compactL_eq (j : Json) : compactL j = j.compact := by
  apply String.ext
  rw [compactL, run_toList, Json.compact, strOf_eq, String.toList_ofList]
  simp [Task.text]

end Impl.Json
