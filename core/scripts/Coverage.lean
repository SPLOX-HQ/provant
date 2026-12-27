/-
Checks the project constants reached by the program against their respective proof roots.
From core/, after `lake build Final PriceBooks EndpointPolicy Settle Limits Edge app Provant` (or `bench`
for the benchmark):

    lake env lean --run scripts/Coverage.lean Main
    lake env lean --run scripts/Coverage.lean Export
    lake env lean --run scripts/Coverage.lean Bench

A module with a proof of its own (`owners`) must be in the closure of that proof, and everything else
in that of Final.correct. The closures are not combined: a new proof must not cover an unrelated
change to an old command. What `Impl.run` does not reach is there for one of the owners alone, and
their proofs cover it. Check the library exports as well as `main` and require each proved entry
point. JSON and C glue remain trusted.

Prints what is not covered and exits 1; exits 0 with the counts otherwise.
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

/-- The module a constant is defined in. -/
def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

/-- The libraries of the project whose code a proof has to cover. -/
def proved : List Name := [`Impl, `Spec, `Critic, `Final, `PriceBooks, `EndpointPolicy, `Settle, `Limits, `Edge]

/-- The modules with a proof of their own: `Spec.X`, `Impl.X` and `X`, with what is under them. -/
def owners : List Name := [`PriceBooks, `EndpointPolicy, `Settle, `Limits, `Edge]

def owner (m : Name) : Option Name :=
  owners.find? fun x => x.isPrefixOf m || (`Spec ++ x).isPrefixOf m || (`Impl ++ x).isPrefixOf m

/-- A type's recursors say nothing the type does not. -/
def subject : Name → Name
  | .str t s => if s = "rec" || s = "casesOn" then t else .str t s
  | n => n

def main (args : List String) : IO UInt32 := do
  let entry := (args.head?.getD "Main").toName
  initSearchPath (← findSysroot)
  let env ← importModules (#[{ module := entry }, { module := `Final }] ++ owners.toArray.map ({ module := · })) {}
  let roots := if entry == `Export then
    [`call, `sessionLineExport, `streamOpen, `streamStep, `errorText, `numTextStr, `readNumber,
      `readJsonCore, `jsonCheck] else [`main]
  for n in roots ++ [`Final.correct] ++ owners.map (· ++ `correct) do
    unless env.contains n do
      IO.eprintln s!"{n} is not there for {entry}"
      return 1
  let binary := closure env roots {}
  let final := closure env [`Final.correct] {}
  let ran := closure env [`Impl.run] {}
  let proofs := owners.map fun x => (x, closure env [x ++ `correct] {})
  let mine := binary.toList.filter fun n =>
    match moduleOf env n with
    | some m => m != entry && proved.contains m.getRoot
    | none => false
  unless mine.any (fun n => (moduleOf env n).any (·.getRoot == `Impl)) do
    IO.eprintln s!"the main of {entry} uses nothing of Impl: the binary is not the proved program"
    return 1
  if entry == `Main || entry == `Export then
    for cmd in if entry == `Main then [`main] else [`call, `sessionLineExport] do
      let uses := closure env [cmd] {}
      for n in [`Impl.run, `Impl.priceBooks, `Impl.EndpointPolicy.valid, `Impl.EndpointPolicy.attach,
          `Impl.Settle.verdict, `Impl.Settle.receipt, `Impl.Limits.wait, `Impl.Limits.check, `Impl.Limits.fits, `Impl.Limits.reserve,
          `Impl.Edge.whole, `Impl.Edge.failed, `Impl.Edge.policies, `Impl.Edge.arrival, `Impl.Edge.holds,
          `Impl.Edge.admitted] do
        unless uses.contains n do
          IO.eprintln s!"{cmd} must reach {n}"
          return 1
  if entry == `Export then
    let uses := closure env [`streamStep] {}
    for n in [`Impl.Edge.Live.bytes, `Impl.Edge.Live.finish, `Impl.Edge.Live.settled] do
      unless uses.contains n do
        IO.eprintln s!"streamStep must reach {n}"
        return 1
  let owned := fun n => (moduleOf env n).bind owner
  let covered := fun n =>
    let s := subject n
    match owned n with
    | some x => (proofs.lookup x).any (·.contains s)
    | none => final.contains s || (!ran.contains n && proofs.any (·.2.contains s))
  let bare := mine.filter (!covered ·)
  if bare.isEmpty then
    let count := fun x => (mine.filter (owned · == x)).length
    let own := owners.map fun x => s!"{count (some x)} under {x}.correct"
    IO.println s!"covered: {entry}: {count none} constants under Final.correct, {", ".intercalate own}"
    return 0
  IO.eprintln s!"not covered ({bare.length} of {mine.length}):"
  for n in bare do
    IO.eprintln s!"  {n} (requires {((owned n).getD `Final) ++ `correct})"
  IO.eprintln "Only reading and printing belong in the glue. Other code must be covered by its correctness theorem."
  return 1
