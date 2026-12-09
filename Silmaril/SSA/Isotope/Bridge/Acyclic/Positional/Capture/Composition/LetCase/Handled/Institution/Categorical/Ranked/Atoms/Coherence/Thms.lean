module

public import Silmaril.SSA.Isotope.LetSeq.StraightLine.Structural.Categorical.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Typed.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Composition.LetCase.Handled.Institution.AtomCoherence

/-! # Region coherence of the ordered trace interpretation with atoms

The existing ordered trace interpretation gives every atom the carrier
`Nat`. The existing proof that its native region witnesses are coherent is
stated for the atom-free types. The same erasure argument applies at any
atom carriers, so the interpretation with atoms can be a model of the
existing rooms.

`kleisli_region_coherent` states the argument for the Kleisli category of any
lawful Elgot monad on `Type`, at any atom carriers, provided bottom-effect
primitives are interpreted purely; `kleisli_region_coherent_any` needs no
effect annotation at all.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Positional.Capture.Composition.Handled.Institution

open CategoryTheory Silmaril.Elgot
open LambdaSSA.Semantics.Categorical (RegionTypingCoherent)
open LambdaSSA.Semantics.Interaction.Typed (AtomValues)
open LetIter.Semantics.Categorical (ofTypeModel ofInstructionModel)
open LetSeq.StraightLine.Structural.Categorical (traceJ traceTypes traceInstructions)
open scoped LetSeq.StraightLine.Structural

/-- The ordered trace interpretation whose atoms are natural numbers has
coherent native region witnesses at every exact input and exit interface. -/
theorem atomTrace_region_coherent {α Φ : Type} [HasTy Φ (Ty α)] :
    letI := traceInstructions (α := α) (Φ := Φ)
    RegionTypingCoherent (Φ := Φ) (traceJ (α := α) (Φ := Φ)) (traceTypes α) :=
  atomTrace_region_coherent_proof

/-- The Kleisli category of a lawful Elgot monad, with the free-type
interpretation over any atom carriers `W`, has coherent native region
witnesses when bottom-effect primitives are interpreted purely. -/
theorem kleisli_region_coherent {κ : Type} (W : κ → Type) {m : Type → Type} [Monad m] [LawfulMonad m]
    [Iterate m] [LawfulElgotMonad m] {Φ : Type} [HasTy Φ (Ty κ)] [HasEff Φ Bool]
    (M : Isotope.Semantics.InstructionModel (Ty.denote W) Φ m)
    (pureM : Isotope.Semantics.InstructionModel.RespectsPure (ε := Bool) M) (bad : {X : Type} → m X) :
    letI := ofInstructionModel (Ty.denote W) M
    RegionTypingCoherent (Φ := Φ) (Kleisli.Adjunction.toKleisli (ofTypeMonad m)) (ofTypeModel (Ty.denote W)) :=
  let _ : AtomValues κ := ⟨W⟩
  kleisli_region_coherent_proof M pureM bad

/-- The same with no purity data at all. Region coherence mentions only the
effectful interpretation; the erasure argument runs with every primitive
annotated effectful, where respecting purity is vacuous. -/
theorem kleisli_region_coherent_any {κ : Type} (W : κ → Type) {m : Type → Type} [Monad m] [LawfulMonad m]
    [Iterate m] [LawfulElgotMonad m] {Φ : Type} [HasTy Φ (Ty κ)]
    (M : Isotope.Semantics.InstructionModel (Ty.denote W) Φ m) (bad : {X : Type} → m X) :
    letI := ofInstructionModel (Ty.denote W) M
    RegionTypingCoherent (Φ := Φ) (Kleisli.Adjunction.toKleisli (ofTypeMonad m)) (ofTypeModel (Ty.denote W)) :=
  let _ : AtomValues κ := ⟨W⟩
  kleisli_region_coherent_any_proof M bad

end Silmaril.Isotope.LambdaSSA.Acyclic.Positional.Capture.Composition.Handled.Institution
