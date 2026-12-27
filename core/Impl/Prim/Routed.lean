import Impl.Prim.Json
/-
Impl.Prim.Routed: what the router adds and takes out of a request and a reply, by loops. The
specification walks the members and the messages with one stack frame each (`dropKey`,
`unrouteMessageMembers`, `unrouteItems`, `unrouteMembers`, `push`, `addRoute`); here they are turned
into lists by loops (`Members.toListR`, `Items.toListR`), filtered and mapped (loops), and turned
back (`ofListR`). `addRoute` walks the members keeping those passed reversed.
Contract: `fR_eq : @fR = @f` for each of the six.
-/
namespace Spec.Routed
open Json

theorem members_ofList_toList : ∀ ms : Json.Members, Members.ofList ms.toList = ms
  | .nil => rfl
  | .cons k v t => by simp [Members.toList, Members.ofList, members_ofList_toList t]

def dropKeyR (k : String) (ms : Json.Members) : Json.Members :=
  Members.ofListR ((Members.toListR ms).filter fun p => if p.1 = k then false else true)

theorem dropKey_list (k : String) : ∀ ms : Json.Members,
    dropKey k ms = Members.ofList (ms.toList.filter fun p => if p.1 = k then false else true)
  | .nil => rfl
  | .cons k' v t => by
    by_cases h : k' = k
    · simp [dropKey, Members.toList, h, dropKey_list k t]
    · simp [dropKey, Members.toList, Members.ofList, h, dropKey_list k t]

theorem dropKeyR_eq : @dropKeyR = @dropKey := by
  funext k ms
  rw [dropKeyR, Members.ofListR_eq, Members.toListR_eq, dropKey_list]

/-- A member of a message, unrouted. -/
def umv (k : String) (v : Json) : Json :=
  if k = "provant" then (match v with | .obj sm => .obj (dropKeyR "route" sm) | v => v) else v

def unrouteMessageMembersR (ms : Json.Members) : Json.Members :=
  Members.ofListR ((Members.toListR ms).map fun p => (p.1, umv p.1 p.2))

theorem unrouteMessageMembers_list : ∀ ms : Json.Members,
    unrouteMessageMembers ms = Members.ofList (ms.toList.map fun p => (p.1, umv p.1 p.2))
  | .nil => rfl
  | .cons k v t => by
    simp only [unrouteMessageMembers, Members.toList, List.map, Members.ofList,
      unrouteMessageMembers_list t, umv, dropKeyR_eq]
    rfl

theorem unrouteMessageMembersR_eq : @unrouteMessageMembersR = @unrouteMessageMembers := by
  funext ms
  rw [unrouteMessageMembersR, Members.ofListR_eq, Members.toListR_eq, unrouteMessageMembers_list]

/-- A message, unrouted (`unrouteMessage`). -/
def um (m : Json) : Json :=
  match m with
  | .obj ms => .obj (unrouteMessageMembersR ms)
  | m => m

theorem um_eq (m : Json) : um m = unrouteMessage m := by
  cases m <;> simp [um, unrouteMessage, unrouteMessageMembersR_eq]

def unrouteItemsR (is : Json.Items) : Json.Items :=
  Items.ofListR ((Items.toListR is).map um)

theorem unrouteItems_list : ∀ is : Json.Items,
    unrouteItems is = Items.ofList (is.toList.map um)
  | .nil => rfl
  | .cons m t => by
    simp only [unrouteItems, Items.toList, List.map, Items.ofList, unrouteItems_list t, um_eq]

theorem unrouteItemsR_eq : @unrouteItemsR = @unrouteItems := by
  funext is
  rw [unrouteItemsR, Items.ofListR_eq, Items.toListR_eq, unrouteItems_list]

/-- A top-level member, unrouted: none for `"provider"`. -/
def utop (p : String × Json) : Option (String × Json) :=
  if p.1 = "provider" then none
  else some (p.1, if p.1 = "messages" then (match p.2 with | .arr is => .arr (unrouteItemsR is) | v => v) else p.2)

def unrouteMembersR (ms : Json.Members) : Json.Members :=
  Members.ofListR ((Members.toListR ms).filterMap utop)

theorem unrouteMembers_list : ∀ ms : Json.Members,
    unrouteMembers ms = Members.ofList (ms.toList.filterMap utop)
  | .nil => rfl
  | .cons k v t => by
    by_cases h : k = "provider"
    · simp [unrouteMembers, Members.toList, utop, h, unrouteMembers_list t]
    · simp [unrouteMembers, Members.toList, utop, h, Members.ofList, unrouteMembers_list t,
        unrouteItemsR_eq]
      rfl

theorem unrouteMembersR_eq : @unrouteMembersR = @unrouteMembers := by
  funext ms
  rw [unrouteMembersR, Members.ofListR_eq, Members.toListR_eq, unrouteMembers_list]

def pushR (k : String) (v : Json) (ms : Json.Members) : Json.Members :=
  Members.ofListR (Members.toListR ms ++ [(k, v)])

theorem push_list (k : String) (v : Json) : ∀ ms : Json.Members,
    push k v ms = Members.ofList (ms.toList ++ [(k, v)])
  | .nil => rfl
  | .cons k' v' t => by simp [push, Members.toList, Members.ofList, push_list k v t]

theorem pushR_eq : @pushR = @push := by
  funext k v ms
  rw [pushR, Members.ofListR_eq, Members.toListR_eq, push_list]

/-- `addRoute` on the list of members, those passed kept reversed in `acc`. -/
def addRouteL (state : String) (acc : List (String × Json)) : List (String × Json) → List (String × Json)
  | [] => acc.reverseAux [("provant", objOf [("route", .str state)])]
  | (k, v) :: t =>
    match k, v with
    | "provant", .obj sm => acc.reverseAux (("provant", .obj (pushR "route" (.str state) sm)) :: t)
    | k, v => addRouteL state ((k, v) :: acc) t

theorem addRouteL_eq (state : String) : ∀ (ms : Json.Members) (acc : List (String × Json)),
    addRouteL state acc ms.toList = acc.reverseAux (addRoute state ms).toList
  | .nil, acc => rfl
  | .cons k v t, acc => by
    simp only [Members.toList, addRouteL, addRoute, pushR_eq]
    split
    · simp [Members.toList]
    · rw [addRouteL_eq state t]
      simp [Members.toList, List.reverseAux]

def addRouteR (state : String) (ms : Json.Members) : Json.Members :=
  Members.ofListR (addRouteL state [] (Members.toListR ms))

theorem addRouteR_eq : @addRouteR = @addRoute := by
  funext state ms
  rw [addRouteR, Members.ofListR_eq, Members.toListR_eq, addRouteL_eq]
  simp [List.reverseAux, members_ofList_toList]

end Spec.Routed
