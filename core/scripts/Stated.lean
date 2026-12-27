/-
Checks what a theorem of the project states and which axioms it rests on, as Lean recorded them.
From core/, once `lake build Critic Final` is done:

    lake env lean --run scripts/Stated.lean Final.correct Forma.Correct Spec.spec Impl.run
    lake env lean --run scripts/Stated.lean Critic.holds Forma.Validated Spec.spec \
      Critic.allowed Critic.forbidden Critic.Laws

The first name has to be a theorem whose statement is the second applied, last, to exactly the
constants that follow, and which rests on no axiom but Lean's three (propext, Classical.choice,
Quot.sound).

It is asked of the compiled theorem and not of its source because a source can be made to read as
one thing and mean another: this file is parsed with Lean's own syntax and none of the project's,
and it names constants, not text.

Exits 0 when it is so; says what the theorem states or rests on and exits 1 otherwise.
-/
import Lean
open Lean

/-- Every constant `todo` uses, through types and values. -/
partial def closure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then closure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => closure env rest seen
      | some ci => closure env (ci.getUsedConstantsAsSet.toList ++ rest) seen

def trusted : List Name := [`propext, `Classical.choice, `Quot.sound]

def main (args : List String) : IO UInt32 := do
  let subject :: head :: last := args.map String.toName
    | IO.eprintln "usage: Stated.lean <theorem> <head> <constant>..."; return 2
  let wanted := s!"{head} {" ".intercalate (last.map toString)}"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := subject.getRoot }] {}
  let some info := env.find? subject
    | IO.eprintln s!"{subject} is not there"; return 1
  let .thmInfo proof := info
    | IO.eprintln s!"{subject} is not a theorem"; return 1
  let type := proof.type.consumeMData
  let given := type.getAppArgs.toList
  let said := given.drop (given.length - last.length)
  unless type.getAppFn.isConstOf head && said.length == last.length
      && (said.zip last).all (fun (a, n) => a.isConstOf n) do
    IO.eprintln s!"{subject} does not state `{wanted}`. It states:\n  {type}"
    return 1
  let rests := (closure env [subject] {}).toList.filter fun n =>
    match env.find? n with
    | some (.axiomInfo _) => !trusted.contains n
    | _ => false
  unless rests.isEmpty do
    IO.eprintln s!"{subject} rests on what is not proved: {", ".intercalate (rests.map toString)}"
    return 1
  IO.println s!"{subject} : {wanted}"
  return 0
