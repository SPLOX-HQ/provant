/-
Forma: the frame a program is derived in.

A system is what the outside may see of it for each input. A specification is a system that allows
many observations where the choice is real; an implementation is a system whose observation its
code decides. `A ⊑ B`: every behaviour of `A` is allowed by `B`. Refinement is reflexive and
transitive, so a chain `S ⊒ V0 ⊒ V1 ⊒ … ⊒ Vn` ends in a `Vn` that refines `S`.

Refinement alone is satisfied by a system that does nothing, so an implementation is also total:
for every input it has an observation. A function is total by construction, which is why the
final theorem is stated of a function (`Correct`).
-/
namespace Forma

/-- What a system may show (`O`) for each input (`I`). -/
abbrev System (I : Type u) (O : Type v) : Type (max u v) := I → O → Prop

variable {I : Type u} {O : Type v}

/-- `A ⊑ B`: every behaviour of `A` is one `B` allows. -/
def Refines (A B : System I O) : Prop := ∀ i o, A i o → B i o

@[inherit_doc] infix:50 " ⊑ " => Refines

theorem Refines.refl (A : System I O) : A ⊑ A := fun _ _ h => h

theorem Refines.trans {A B C : System I O} (hab : A ⊑ B) (hbc : B ⊑ C) : A ⊑ C :=
  fun i o h => hbc i o (hab i o h)

/-- A system that has an observation for every input: it never answers with nothing. -/
def Total (A : System I O) : Prop := ∀ i, ∃ o, A i o

/-- The system of a function: for each input, exactly what the function returns. -/
def ofFun (f : I → O) : System I O := fun i o => o = f i

theorem ofFun_total (f : I → O) : Total (ofFun f) := fun i => ⟨f i, rfl⟩

theorem ofFun_refines_iff {f : I → O} {S : System I O} : ofFun f ⊑ S ↔ ∀ i, S i (f i) :=
  ⟨fun h i => h i (f i) rfl, fun h i _ e => e ▸ h i⟩

/-- A faster function that returns what a slower one does refines it: the form of an optimisation
that changes no behaviour. -/
theorem ofFun_congr {f g : I → O} (h : ∀ i, f i = g i) : ofFun f ⊑ ofFun g :=
  fun i _ e => Eq.trans e (h i)

/-- The final theorem of a derived program: the function the binary runs shows only what the
specification allows. It is a function, so it shows something for every input (`ofFun_total`). -/
def Correct (S : System I O) (f : I → O) : Prop := ofFun f ⊑ S

theorem correct_iff {S : System I O} {f : I → O} : Correct S f ↔ ∀ i, S i (f i) :=
  ofFun_refines_iff

theorem Correct.total {S : System I O} {f : I → O} (_ : Correct S f) : Total (ofFun f) :=
  ofFun_total f

/-- A step of a derivation keeps correctness when the new function returns what the old one did. -/
theorem Correct.of_eq {S : System I O} {f g : I → O} (hg : Correct S g) (h : ∀ i, f i = g i) :
    Correct S f :=
  (ofFun_congr h).trans hg

/-- A derivation from `S`: a first version that refines it, then steps each refining the one
before. Whatever it ends in refines `S` (`Derivation.sound`). -/
inductive Derivation (S : System I O) : System I O → Prop where
  | start {V : System I O} (h : V ⊑ S) : Derivation S V
  | step {V V' : System I O} (d : Derivation S V) (h : V' ⊑ V) : Derivation S V'

theorem Derivation.sound {S V : System I O} (d : Derivation S V) : V ⊑ S := by
  induction d with
  | start h => exact h
  | step _ h ih => exact h.trans ih

/-- What a specification is checked against: observations it must allow, observations it must
refuse, and laws it must have. The cases are data, so the claim cannot be weakened by rewording
it. -/
structure Validated (S : System I O) (allowed forbidden : List (I × O))
    (Laws : System I O → Prop) : Prop where
  allowed : ∀ p ∈ allowed, S p.1 p.2
  forbidden : ∀ p ∈ forbidden, ¬ S p.1 p.2
  laws : Laws S

end Forma
