import Spec
/-
Impl.Prim.Seal: `Spec.Digest.json`, `items` and `members` (the canonical digest of a JSON value)
without a recursion that grows with the depth of the value: what is still to digest is kept on a
list (`DJ`), the characters made so far on an Array, and every call is a tail call.
Contract: `jsonR_eq : @jsonR = @json`, `itemsR_eq : @itemsR = @items`,
`membersR_eq : @membersR = @members`.
-/
namespace Spec.Digest

/-- A digest still to make: a value, the rest of an array, the rest of an object. -/
inductive DJ where
  | j (v : Json)
  | is (t : Json.Items)
  | ms (t : Json.Members)

noncomputable def DJ.size : DJ → Nat
  | .j v => sizeOf v
  | .is t => sizeOf t
  | .ms t => sizeOf t

noncomputable def DJ.sizes : List DJ → Nat
  | [] => 0
  | t :: ts => t.size + DJ.sizes ts

def jRun (acc : Array Char) : List DJ → Array Char
  | [] => acc
  | .j .null :: K => jRun (acc.push 'z') K
  | .j (.bool b) :: K => jRun (acc.push 'b' ++ (bool b).toArray) K
  | .j (.num m e) :: K => jRun (acc.push 'n' ++ (int m ++ nat e).toArray) K
  | .j (.numLit s) :: K => jRun (acc.push 'l' ++ (str s).toArray) K
  | .j (.str s) :: K => jRun (acc.push 's' ++ (str s).toArray) K
  | .j (.arr is) :: K => jRun (acc.push 'a') (.is is :: K)
  | .j (.obj ms) :: K => jRun (acc.push 'o') (.ms ms :: K)
  | .is .nil :: K => jRun (acc.push ']') K
  | .is (.cons h t) :: K => jRun (acc.push ',') (.j h :: .is t :: K)
  | .ms .nil :: K => jRun (acc.push '}') K
  | .ms (.cons k v t) :: K => jRun (acc.push ',' ++ (str k).toArray) (.j v :: .ms t :: K)
termination_by K => DJ.sizes K
decreasing_by
  all_goals simp only [DJ.sizes, DJ.size, Json.arr.sizeOf_spec, Json.obj.sizeOf_spec,
    Json.Items.cons.sizeOf_spec, Json.Members.cons.sizeOf_spec, Json.null.sizeOf_spec,
    Json.bool.sizeOf_spec, Json.num.sizeOf_spec, Json.str.sizeOf_spec,
    Json.numLit.sizeOf_spec, Json.Items.nil.sizeOf_spec, Json.Members.nil.sizeOf_spec]
  all_goals omega

/-- The characters of a pending digest. -/
def DJ.chars : DJ → List Char
  | .j v => json v
  | .is t => items t
  | .ms t => members t

theorem jRun_eq (acc : Array Char) (K : List DJ) :
    (jRun acc K).toList = acc.toList ++ K.flatMap DJ.chars := by
  fun_induction jRun acc K <;> simp_all [DJ.chars, json, items, members]

def jsonR (j : Json) : List Char := (jRun #[] [.j j]).toList
def itemsR (is : Json.Items) : List Char := (jRun #[] [.is is]).toList
def membersR (ms : Json.Members) : List Char := (jRun #[] [.ms ms]).toList

theorem jsonR_eq : @jsonR = @json := by
  funext j; simp [jsonR, jRun_eq, DJ.chars]

theorem itemsR_eq : @itemsR = @items := by
  funext is; simp [itemsR, jRun_eq, DJ.chars]

theorem membersR_eq : @membersR = @members := by
  funext ms; simp [membersR, jRun_eq, DJ.chars]

end Spec.Digest
