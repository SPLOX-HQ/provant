import Impl.Mirror.Stream
/-
Impl.Prim.Stream: the list recursions of `Spec.Stream` as loops: the bytes of a feed (`bytes`), the
frames (`frames`), the pieces shown to the client (`pieces`) and the calls added at the end
(`restCalls`), each with what it has made so far in an Array.
Contract: `bytesR_eq`, `framesR_eq`, `piecesR_eq`, `restCallsR_eq` (`@fR = @f`).
-/
namespace Spec.Stream
open Json

/-- One step after another, the deltas put together and the first failure kept. -/
def foldStep {σ α : Type} (g : σ → α → σ × List Delta × Option Fail) : σ → List α → σ × List Delta × Option Fail
  | st, [] => (st, [], none)
  | st, x :: xs =>
    let (st, ds, f) := g st x
    let (st, ds', f') := foldStep g st xs
    (st, ds ++ ds', f.or f')

/-- `foldStep` as a loop. -/
def foldStepA {σ α : Type} (g : σ → α → σ × List Delta × Option Fail) (st : σ) (acc : Array Delta)
    (fl : Option Fail) : List α → σ × List Delta × Option Fail
  | [] => (st, acc.toList, fl)
  | x :: xs =>
    let (st, ds, f) := g st x
    foldStepA g st (acc ++ ds.toArray) (fl.or f) xs

theorem foldStepA_eq {σ α : Type} (g : σ → α → σ × List Delta × Option Fail) : ∀ (xs : List α) (st : σ)
    (acc : Array Delta) (fl : Option Fail),
    foldStepA g st acc fl xs =
      ((foldStep g st xs).1, acc.toList ++ (foldStep g st xs).2.1, fl.or (foldStep g st xs).2.2)
  | [], st, acc, fl => by simp [foldStepA, foldStep, Option.or_none]
  | x :: xs, st, acc, fl => by
    rw [foldStepA, foldStep]
    rcases g st x with ⟨st1, ds, f⟩
    simp only []
    rw [foldStepA_eq g xs st1]
    simp [Option.or_assoc, List.append_assoc]

theorem bytes_fold (m : Module) : ∀ (bs : List UInt8) (st : St), bytes m st bs = foldStep (byte m) st bs
  | [], st => rfl
  | b :: bs, st => by rw [bytes, foldStep]; simp only [bytes_fold m bs]

/-- `bytes` as a loop. -/
def bytesR (m : Module) (st : St) (bs : List UInt8) : St × List Delta × Option Fail :=
  foldStepA (byteR m) st #[] none bs

theorem bytesR_eq : @bytesR = @bytes := by
  funext m st bs
  rw [bytesR, byteR_eq, foldStepA_eq, bytes_fold]
  simp

/-- One frame (`frames`' step). -/
def frameStep (m : Module) (st : St) (f : EventFrame) : St × List Delta × Option Fail :=
  let st := { st with setup := coreSetup m }
  if st.phase ≠ .streaming then (st, [], none) else item st (.frame f)

def frameStepR (m : Module) (st : St) (f : EventFrame) : St × List Delta × Option Fail :=
  let st := { st with setup := coreSetup m }
  if st.phase ≠ .streaming then (st, [], none) else itemR st (.frame f)

theorem frames_fold (m : Module) : ∀ (fs : List EventFrame) (st : St), frames m st fs = foldStep (frameStep m) st fs
  | [], st => rfl
  | f :: fs, st => by rw [frames, foldStep]; simp only [frames_fold m fs]; rfl

/-- `frames` as a loop. -/
def framesR (m : Module) (st : St) (fs : List EventFrame) : St × List Delta × Option Fail :=
  foldStepA (frameStepR m) st #[] none fs

theorem framesR_eq : @framesR = @frames := by
  funext m st fs
  have : frameStepR m = frameStep m := by
    funext st f; simp only [frameStepR, frameStep, itemR_eq]
  rw [framesR, this, foldStepA_eq, frames_fold]
  simp

/-- One piece (`pieces`' head). -/
def pieceR (su : StreamSetup) (started : Bool) (d : Delta) : String :=
  let role := if started then [] else [("role", .str "assistant")]
  match d with
  | .logprobs j => chunkR su [("choices", arrOfR [objOfR [("index", nat 0), ("delta", objOfR role),
      ("logprobs", j), ("finish_reason", .null)]])]
  | _ => deltaPieceR su (role ++ d.membersR su)

theorem pieces_cons (su : StreamSetup) (started : Bool) (d : Delta) (ds : List Delta) :
    pieces su started (d :: ds) = pieceR su started d :: pieces su true ds := by
  simp only [pieces, pieceR, chunkR_eq, deltaPieceR_eq, Delta.membersR_eq, Json.arrOfR_eq, Json.objOfR_eq]
  rfl

/-- `pieces` as a loop. -/
def piecesA (su : StreamSetup) (acc : Array String) (started : Bool) : List Delta → Array String
  | [] => acc
  | d :: ds => piecesA su (acc.push (pieceR su started d)) true ds

theorem piecesA_eq (su : StreamSetup) : ∀ (ds : List Delta) (acc : Array String) (started : Bool),
    (piecesA su acc started ds).toList = acc.toList ++ pieces su started ds
  | [], acc, started => by simp [piecesA, pieces]
  | d :: ds, acc, started => by
    rw [piecesA, piecesA_eq su ds, pieces_cons]
    simp

def piecesR (su : StreamSetup) (started : Bool) (ds : List Delta) : List String :=
  (piecesA su #[] started ds).toList

theorem piecesR_eq : @piecesR = @pieces := by
  funext su started ds
  rw [piecesR, piecesA_eq]
  simp

/-- `argsAgree` with `Client.argsFitR`. -/
def argsAgreeR (p : Profile) (st : St) (sc : ShownCall) (i : Nat) (a : Json.Members) : Bool :=
  match p.module with
  | .responses _ =>
    !sc.argsShown ||
      match st.blocks.find? (·.toolIndex == some i) with
      | some b => Client.argsFitR b.arguments a
      | none => true
  | _ => true

theorem argsAgreeR_eq : @argsAgreeR = @argsAgree := by
  funext p st sc i a
  simp only [argsAgreeR, argsAgree, Client.argsFitR_eq]
  rfl

/-- What `restCalls` adds for call `i` (`here`). -/
def hereR (p : Profile) (c : Conversation) (st : St) (i : Nat) (id n : String) (a : Json.Members) :
    Option (List Delta) :=
  match st.calls[i]? with
  | some sc =>
    if clientIdR p c sc.position sc.id = id ∧ sc.name = n ∧ argsAgreeR p st sc i a = true then
      some (if sc.argsShown then [] else [Delta.args i (Client.argsTextR a)])
    else none
  | none => some [Delta.finalCall i id n, Delta.args i (Client.argsTextR a)]

theorem restCalls_cons (p : Profile) (c : Conversation) (st : St) (i : Nat) (id n : String) (a : Json.Members)
    (cs : List (String × String × Json.Members)) :
    restCalls p c st i ((id, n, a) :: cs) =
      (match hereR p c st i id n a, restCalls p c st (i + 1) cs with
       | some h, some m => some (h ++ m)
       | _, _ => none) := by
  simp only [restCalls, hereR, clientIdR_eq, Client.argsTextR_eq, argsAgreeR_eq]
  rfl

/-- `restCalls` as a loop. -/
def restCallsA (p : Profile) (c : Conversation) (st : St) (acc : Array Delta) :
    Nat → List (String × String × Json.Members) → Option (List Delta)
  | _, [] => some acc.toList
  | i, (id, n, a) :: cs =>
    match hereR p c st i id n a with
    | some h => restCallsA p c st (acc ++ h.toArray) (i + 1) cs
    | none => none

theorem restCallsA_eq (p : Profile) (c : Conversation) (st : St) :
    ∀ (cs : List (String × String × Json.Members)) (i : Nat) (acc : Array Delta),
    restCallsA p c st acc i cs = (restCalls p c st i cs).map (acc.toList ++ ·)
  | [], i, acc => by simp [restCallsA, restCalls]
  | (id, n, a) :: cs, i, acc => by
    rw [restCallsA, restCalls_cons]
    cases hereR p c st i id n a with
    | none => rfl
    | some h =>
      simp only []
      rw [restCallsA_eq p c st cs (i + 1)]
      cases restCalls p c st (i + 1) cs <;> simp

def restCallsR (p : Profile) (c : Conversation) (st : St) (i : Nat)
    (cs : List (String × String × Json.Members)) : Option (List Delta) :=
  restCallsA p c st #[] i cs

theorem restCallsR_eq : @restCallsR = @restCalls := by
  funext p c st i cs
  rw [restCallsR, restCallsA_eq]
  cases restCalls p c st i cs <;> simp

end Spec.Stream
