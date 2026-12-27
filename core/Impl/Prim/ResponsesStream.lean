import Spec
/-
Impl.Prim.ResponsesStream: `Spec.Stream.Resp.render` by a loop: the events are pushed onto an Array.

Contract: `renderR_eq : @renderR = @render`.
-/
namespace Spec.Stream.Resp

def renderA (su : StreamSetup) (os : List Out) (acc : Array Ev) : List Delta → Array Ev
  | [] => acc
  | d :: ds => renderA su (step su os d) (acc ++ (events su os d).toArray) ds

theorem renderA_toList (su : StreamSetup) : ∀ (ds : List Delta) (os : List Out) (acc : Array Ev),
    (renderA su os acc ds).toList = acc.toList ++ render su os ds
  | [], os, acc => by simp [renderA, render]
  | d :: ds, os, acc => by
    rw [renderA, renderA_toList su ds]
    simp [render, List.append_assoc]

def renderR (su : StreamSetup) (os : List Out) (ds : List Delta) : List Ev :=
  (renderA su os #[] ds).toList

theorem renderR_eq : @renderR = @render := by
  funext su os ds
  rw [renderR, renderA_toList]
  simp

end Spec.Stream.Resp
