module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.WorldStep.Thms
public import Silmaril.SSA.Krishnaswami599.RA.Atomic.World.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.SchedNom.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolParts.Thms
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.RA.Atomic.WorldStep

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/WorldStep.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem₀ Mem : Type} [NomSepAlg 𝔸 Mem₀] [NomSepAlg 𝔸 Mem] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {MR₀ : Machine 𝔸 (S.withView 𝔸) Mem₀} {MR : Machine 𝔸 (S.withView 𝔸) Mem}
  {MB : Beside MR₀ MR} {semR : RSem 𝔸 Mem Fml} {E : XFam 𝔸 S Mem Fml} {W : WExt MB E}
  {Qm : RPostQ 𝔸 Mem Fml X} {Spm : RPostS 𝔸 Mem Fml} {g : Part 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {m m' : Mem₀} {d : WData 𝔸 S Mem Fml X} {z : Part 𝔸 Mem Fml}

/-- **A run that exits, up to its names.**  A run of the RA pool that exits from a good
configuration has the outcome, that is the result, the view of the main thread and the memory under
the new names, of a run whose last configuration is good; there the main thread has its
postcondition, with more names known.  The run is the one given, with the names of each step
moved away from the names known (`RPoolExitsV.chain`). -/
theorem Good.exits (hE : MR₀.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    {B : Finset 𝔸} {x : X} {V : RA.View 𝔸} (h : Good MB semR W Qm Spm g D σ 𝒱 m d z)
    (hx : RPoolExitsV MR₀ (σ, 𝒱) m B x V m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem₀) (D₁ : Finset 𝔸)
      (p₁ : Part 𝔸 Mem Fml),
      Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) ∧ D ⊆ D₁ ∧ (x₁, V₁, p₁) ∈ Qm D₁ :=
  Good.proof_exits hE hW1 hQm hSpm h hx

end RAV

end SSA
