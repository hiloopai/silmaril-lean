module

public import Silmaril.SSA.MixedSafety.Machine.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.WorldStep.Thms
import Silmaril.Proofs.SSA.MixedSafety.World

@[expose] public section
namespace Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.SepAlg SSA.RAV
open scoped ProdAlg

variable {𝔸 M L W I : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S A : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (A.Ret k)]
  [NomSepAlg 𝔸 M] [NomSepAlg 𝔸 L] [NomSepAlg 𝔸 W] (El : I → Type) [∀ i, Nominal 𝔸 (El i)]
  {N : Machine 𝔸 (S.withView 𝔸) M} {K : Machine 𝔸 (S.withView 𝔸) L}
  (see : M → W) (M₀ : Machine 𝔸 A W) (hW : NomSepAlg.W1 𝔸 W)

/-- The physical pool and the machine of parts observe the same
projection. The comparison still uses the original memory map. -/
def beside (B : Beside N K) :
    Beside (ghostMach El N see M₀) (ghostMach El K (see ∘ B.mem) M₀) where
  mem := B.mem
  fault := by exact (Proofs.SSA.MixedSafety.beside El see M₀ hW B).fault
  step := by exact (Proofs.SSA.MixedSafety.beside El see M₀ hW B).step

variable {F : Type} [Nominal 𝔸 F] {B : Beside N K} {E : XFam 𝔸 S L F}

/-- All extra clauses and the invariant are inherited. A ghost step
keeps the invariant by leaving the entire logical memory unchanged. -/
def world (U : WExt B E) :
    WExt (beside El see M₀ hW B) (ghostFamily El W E) where
  Inv := U.Inv
  base := by exact (Proofs.SSA.MixedSafety.world El see M₀ hW U).base
  extra := by exact (Proofs.SSA.MixedSafety.world El see M₀ hW U).extra

end Silmaril.SSA.MixedSafety
