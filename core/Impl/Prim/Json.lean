import Spec
import Impl.Json
import Impl.Text
/-
Impl.Prim.Json: the R versions of the definitions of Spec.Json whose run-time recursion grows with
the input: lists of items and members converted by loops, characters of a text by `String.toList`,
the compact text by the printer loop of Impl.Json, a JSON text read by the loop reader of Impl.Text,
and the members named `k` counted by a loop over a list of values left.

Contract: `fR_eq : @fR = @f` for each.
-/
namespace Spec

def Json.Items.toListA (acc : Array Json) : Json.Items → Array Json
  | .nil => acc
  | .cons h t => toListA (acc.push h) t

def Json.Items.toListR (is : Json.Items) : List Json := (toListA #[] is).toList

theorem Json.Items.toListA_toList : ∀ (acc : Array Json) (is : Json.Items),
    (toListA acc is).toList = acc.toList ++ is.toList
  | acc, .nil => by simp [toListA, Json.Items.toList]
  | acc, .cons h t => by rw [toListA, toListA_toList]; simp [Json.Items.toList]

theorem Json.Items.toListR_eq : @Json.Items.toListR = @Json.Items.toList := by
  funext is; simp [toListR, toListA_toList]

def Json.Members.toListA (acc : Array (String × Json)) : Json.Members → Array (String × Json)
  | .nil => acc
  | .cons k v t => toListA (acc.push (k, v)) t

def Json.Members.toListR (ms : Json.Members) : List (String × Json) := (toListA #[] ms).toList

theorem Json.Members.toListA_toList : ∀ (acc : Array (String × Json)) (ms : Json.Members),
    (toListA acc ms).toList = acc.toList ++ ms.toList
  | acc, .nil => by simp [toListA, Json.Members.toList]
  | acc, .cons k v t => by rw [toListA, toListA_toList]; simp [Json.Members.toList]

theorem Json.Members.toListR_eq : @Json.Members.toListR = @Json.Members.toList := by
  funext ms; simp [toListR, toListA_toList]

def Json.Items.ofListR (l : List Json) : Json.Items :=
  l.reverse.foldl (fun acc h => .cons h acc) .nil

theorem Json.Items.ofListR_eq : @Json.Items.ofListR = @Json.Items.ofList := by
  funext l
  rw [ofListR, List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons h t ih => simp only [List.foldr_cons, ih, Json.Items.ofList]

def Json.Members.ofListR (l : List (String × Json)) : Json.Members :=
  l.reverse.foldl (fun acc x => .cons x.1 x.2 acc) .nil

theorem Json.Members.ofListR_eq : @Json.Members.ofListR = @Json.Members.ofList := by
  funext l
  rw [ofListR, List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons h t ih => obtain ⟨k, v⟩ := h; simp only [List.foldr_cons, ih, Json.Members.ofList]

def charsR (s : String) : List Char := s.toList

theorem charsR_eq : @charsR = @chars := by
  funext s; exact (chars_eq s).symm

def Json.compactR (j : Json) : String := Impl.Json.compactL j

theorem Json.compactR_eq : @Json.compactR = @Json.compact := by
  funext j; exact Impl.Json.compactL_eq j

def Json.textR (j : Json) : List Char := (Impl.Json.compactL j).toList

theorem Json.textR_eq : @Json.textR = @Json.text := by
  funext j; rw [textR, Impl.Json.compactL_eq, Json.compact, strOf_eq, String.toList_ofList]

def readJsonR (s : String) : Option Json := Impl.readJson s

theorem readJsonR_eq : @readJsonR = @readJson := by
  funext s; exact Impl.readJson_eq s

def argsObjectR (s : String) : Json.Members := if s = "" then .nil else argsRead s ((readJsonR s).bind Json.members?)

theorem argsObjectR_eq : @argsObjectR = @argsObject := by
  funext s; rw [argsObjectR, argsObject, readJsonR_eq]

def readCharsR (cs : List Char) : Option Json := Impl.readJson (String.ofList cs)

theorem readCharsR_eq : @readCharsR = @readChars := by
  funext cs
  rw [readCharsR, Impl.readJson_eq, readJson, ← strOf_eq, chars_strOf]

/-- The members named `k` in the values left, counted by a loop. -/
def Json.countRun (k : String) (acc : Nat) : List Impl.Json.Task → Nat
  | [] => acc
  | .val (.arr is) :: ts => countRun k acc (.items true is :: ts)
  | .val (.obj ms) :: ts => countRun k acc (.members true ms :: ts)
  | .val .null :: ts => countRun k acc ts
  | .val (.bool _) :: ts => countRun k acc ts
  | .val (.num _ _) :: ts => countRun k acc ts
  | .val (.numLit _) :: ts => countRun k acc ts
  | .val (.str _) :: ts => countRun k acc ts
  | .items _ .nil :: ts => countRun k acc ts
  | .items _ (.cons h t) :: ts => countRun k acc (.val h :: .items false t :: ts)
  | .members _ .nil :: ts => countRun k acc ts
  | .members _ (.cons k' v t) :: ts =>
    countRun k (acc + if k' = k then 1 else 0) (.val v :: .members false t :: ts)
termination_by ts => Impl.Json.tasksSize ts
decreasing_by
  all_goals simp only [Impl.Json.tasksSize, Impl.Json.Task.size, Json.arr.sizeOf_spec,
    Json.obj.sizeOf_spec, Json.Items.cons.sizeOf_spec, Json.Members.cons.sizeOf_spec,
    Json.Items.nil.sizeOf_spec, Json.Members.nil.sizeOf_spec, Json.null.sizeOf_spec,
    Json.bool.sizeOf_spec, Json.num.sizeOf_spec, Json.numLit.sizeOf_spec, Json.str.sizeOf_spec]
  all_goals omega

/-- What a task counts. -/
def Json.taskCount (k : String) : Impl.Json.Task → Nat
  | .val j => countKey k j
  | .items _ is => countKeyItems k is
  | .members _ ms => countKeyMembers k ms

theorem Json.countRun_eq (k : String) (acc : Nat) (ts : List Impl.Json.Task) :
    countRun k acc ts = acc + (ts.map (taskCount k)).sum := by
  induction acc, ts using countRun.induct (k := k) with
  | case1 acc => simp [countRun]
  | case2 acc is ts ih => rw [countRun, ih]; simp [taskCount, countKey]
  | case3 acc ms ts ih => rw [countRun, ih]; simp [taskCount, countKey]
  | case4 acc ts ih => rw [countRun, ih]; simp [taskCount, countKey]
  | case5 acc b ts ih => rw [countRun, ih]; simp [taskCount, countKey]
  | case6 acc m e ts ih => rw [countRun, ih]; simp [taskCount, countKey]
  | case7 acc x ts ih => rw [countRun, ih]; simp [taskCount, countKey]
  | case8 acc x ts ih => rw [countRun, ih]; simp [taskCount, countKey]
  | case9 acc f ts ih => rw [countRun, ih]; simp [taskCount, countKeyItems]
  | case10 acc f h t ts ih => rw [countRun, ih]; simp [taskCount, countKeyItems]; omega
  | case11 acc f ts ih => rw [countRun, ih]; simp [taskCount, countKeyMembers]
  | case12 acc f k' v t ts ih =>
    rw [countRun]; simp only [dite_eq_ite] at ih; rw [ih]; simp [taskCount, countKeyMembers]; omega

def Json.countKeyR (k : String) (j : Json) : Nat := countRun k 0 [.val j]

theorem Json.countKeyR_eq : @Json.countKeyR = @Json.countKey := by
  funext k j; simp [countKeyR, countRun_eq, taskCount]


def Utf8.goA (out : Array Char) : List Nat → Nat → Nat → Array Char
  | [], _, _ => out
  | b :: r, _, 0 =>
    if b < 0x80 then goA (out.push (Char.ofNat b)) r 0 0
    else if b < 0xE0 then goA out r (b % 32) 1
    else if b < 0xF0 then goA out r (b % 16) 2
    else goA out r (b % 8) 3
  | b :: r, acc, n + 1 =>
    if n = 0 then goA (out.push (Char.ofNat (acc * 64 + b % 64))) r 0 0
    else goA out r (acc * 64 + b % 64) n

theorem Utf8.goA_toList : ∀ (out : Array Char) (bs : List Nat) (acc n : Nat),
    (goA out bs acc n).toList = out.toList ++ Utf8.go bs acc n
  | out, [], _, _ => by simp [goA, Utf8.go]
  | out, b :: r, acc, 0 => by
    simp only [goA, Utf8.go]
    split
    · rw [goA_toList]; simp
    · split
      · rw [goA_toList]
      · split <;> rw [goA_toList]
  | out, b :: r, acc, n + 1 => by
    simp only [goA, Utf8.go]
    split
    · rw [goA_toList]; simp
    · rw [goA_toList]

def Utf8.goR (bs : List Nat) (acc n : Nat) : List Char := (goA #[] bs acc n).toList

theorem Utf8.goR_eq : @Utf8.goR = @Utf8.go := by
  funext bs acc n; simp [goR, goA_toList]

namespace Sse

def linesA (acc : Array (List Char)) (cur : List Char) : List Char → Array (List Char)
  | [] => acc
  | '\r' :: '\n' :: r => linesA (acc.push cur.reverse) [] r
  | '\r' :: r => linesA (acc.push cur.reverse) [] r
  | '\n' :: r => linesA (acc.push cur.reverse) [] r
  | c :: r => linesA acc (c :: cur) r

theorem linesA_toList (acc : Array (List Char)) (cur l : List Char) :
    (linesA acc cur l).toList = acc.toList ++ lines cur l := by
  induction cur, l using lines.induct generalizing acc with
  | case1 cur => simp [linesA, lines]
  | case2 cur r ih => rw [linesA, lines, ih]; simp
  | case3 cur r h ih => rw [linesA, lines, ih]; simp; all_goals assumption
  | case4 cur r ih => rw [linesA, lines, ih]; simp
  | case5 cur c r h1 h2 h3 ih => rw [linesA, lines, ih]; all_goals assumption

def linesR (cur : List Char) (l : List Char) : List (List Char) := (linesA #[] cur l).toList

theorem linesR_eq : @linesR = @lines := by
  funext cur l; simp [linesR, linesA_toList]

def eventsA (acc : Array (List Char)) (buf : Option (List Char)) : List (List Char) → Array (List Char)
  | [] => acc
  | [] :: ls =>
    match buf with
    | some d => eventsA (acc.push d) none ls
    | none => eventsA acc none ls
  | l :: ls =>
    let (name, rest) := l.span (fun c => c != ':')
    let v := match rest with
      | ':' :: ' ' :: v => v
      | ':' :: v => v
      | _ => []
    if name = "data".toList then
      eventsA acc (some (match buf with | some d => d ++ '\n' :: v | none => v)) ls
    else eventsA acc buf ls

theorem eventsA_toList : ∀ (ls : List (List Char)) (acc : Array (List Char)) (buf : Option (List Char)),
    (eventsA acc buf ls).toList = acc.toList ++ events buf ls
  | [], acc, buf => by simp [eventsA, events]
  | [] :: ls, acc, buf => by cases buf <;> simp [eventsA, events, eventsA_toList ls]
  | (c :: l) :: ls, acc, buf => by
    rw [eventsA, events]
    · generalize (c :: l).span (fun c => c != ':') = p
      obtain ⟨name, rest⟩ := p
      simp only []
      by_cases h : name = "data".toList
      · simp only [h, ↓reduceIte, eventsA_toList ls]; rfl
      · simp only [h, ↓reduceIte, eventsA_toList ls]
    all_goals simp

def eventsR (buf : Option (List Char)) (ls : List (List Char)) : List (List Char) := (eventsA #[] buf ls).toList

theorem eventsR_eq : @eventsR = @events := by
  funext buf ls; simp [eventsR, eventsA_toList]

end Sse

namespace Base64

def bytesA (acc : Array UInt8) : List Nat → Array UInt8
  | a :: b :: c :: d :: r =>
    let n := ((a * 64 + b) * 64 + c) * 64 + d
    bytesA (acc ++ #[(n / 65536 % 256).toUInt8, (n / 256 % 256).toUInt8, (n % 256).toUInt8]) r
  | [a, b, c] => let n := (a * 64 + b) * 64 + c; acc ++ #[(n / 1024 % 256).toUInt8, (n / 4 % 256).toUInt8]
  | [a, b] => acc.push ((a * 64 + b) / 16 % 256).toUInt8
  | _ => acc

theorem bytesA_toList (acc : Array UInt8) (l : List Nat) :
    (bytesA acc l).toList = acc.toList ++ bytes l := by
  induction l using bytes.induct generalizing acc with
  | case1 a b c d r ih => rw [bytesA, bytes, ih]; simp
  | case2 a b c => simp [bytesA, bytes]
  | case3 a b => simp [bytesA, bytes]
  | case4 l h1 h2 h3 => rw [bytesA, bytes] <;> simp_all

def bytesR (l : List Nat) : List UInt8 := (bytesA #[] l).toList

theorem bytesR_eq : @bytesR = @bytes := by
  funext l; simp [bytesR, bytesA_toList]

end Base64

end Spec
