module

public import Silmaril.SSA.KrishnaswamiB387.RA.SchedNom.Defs
import Silmaril.Proofs.SSA.KrishnaswamiB387.RA.SchedNom

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SchedNom.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace RAV

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {X : Type} [Nominal 𝔸 X]

/-- A run of the RA pool that exits has a number of steps. -/
theorem RPoolExits.exitsN {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    (h : RPoolExits MR c m B x m') : ∃ n, RPoolExitsN MR n c m B x m' :=
  RPoolExits.proof_exitsN h

/-- The runs of the RA pool that exit in `n` steps are equivariant. -/
theorem RPoolExitsN.smul (hE : MR.Equivariant) {n : ℕ} {c : St 𝔸 S X × Views 𝔸} {m m' : Mem}
    {B : Finset 𝔸} {x : X} (h : RPoolExitsN MR n c m B x m') (π : FinPerm 𝔸) :
    RPoolExitsN MR n (π • c) (π • m) (B.map π.toEmbedding) (π • x) (π • m') :=
  RPoolExitsN.proof_smul hE h π

end RAV

end SSA
