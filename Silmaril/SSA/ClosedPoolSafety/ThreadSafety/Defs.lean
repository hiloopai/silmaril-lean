module

public import Silmaril.SSA.ClosedPoolSafety.Segments.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDTotNames.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDTotLaws.Thms

/-!
# Names hidden by a thread operation

For Neel Krishnaswami's K3(i), take the formulas to be names. Each means
the singleton empty resource. The erased newlock node mentions no formula.
-/

@[expose] public section

universe u

namespace SSA.ClosedPoolSafety

open SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]

/-- A lock whose formula is chosen in the safety proof. Return the fresh lock name. -/
noncomputable def bareLock (𝔸 : Type u) (S : ActSig.{u}) : Tree (thrSig 𝔸 S).R 𝔸 :=
  Tree.op (⟨.inr .newlock, PUnit.unit⟩ : (thrSig 𝔸 S).Act)

/-- All formulas denote the same precise invariant. Each formula carries its own name. -/
def nameSem (_ : 𝔸) : Set (Part 𝔸 W 𝔸) := {emp}

end SSA.ClosedPoolSafety
