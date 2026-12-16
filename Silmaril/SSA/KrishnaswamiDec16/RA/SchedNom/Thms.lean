module

public import Silmaril.SSA.KrishnaswamiDec16.RA.SchedNom.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.SchedNom

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SchedNom.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace RAV

namespace Views

variable (π : FinPerm 𝔸) (𝒱 : Views 𝔸)

theorem smul_view (i : Thr 𝔸) : π • 𝒱.view i = (π • 𝒱).view (π • i) :=
  proof_smul_view π 𝒱 i

theorem smul_lock (ℓ : 𝔸) : π • 𝒱.lock ℓ = (π • 𝒱).lock (π ℓ) :=
  proof_smul_lock π 𝒱 ℓ

theorem smul_setView (i : Thr 𝔸) (V : RA.View 𝔸) :
    π • 𝒱.setView i V = (π • 𝒱).setView (π • i) (π • V) :=
  proof_smul_setView π 𝒱 i V

theorem smul_dropThr (a : 𝔸) : π • 𝒱.dropThr a = (π • 𝒱).dropThr (π a) :=
  proof_smul_dropThr π 𝒱 a

theorem smul_setLock (ℓ : 𝔸) (V : RA.View 𝔸) :
    π • 𝒱.setLock ℓ V = (π • 𝒱).setLock (π ℓ) (π • V) :=
  proof_smul_setLock π 𝒱 ℓ V

theorem smul_dropLock (ℓ : 𝔸) : π • 𝒱.dropLock ℓ = (π • 𝒱).dropLock (π ℓ) :=
  proof_smul_dropLock π 𝒱 ℓ

end Views

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {X : Type} [Nominal 𝔸 X]

/-- The steps of the RA pool are equivariant. -/
theorem RPoolStep.smul (hE : MR.Equivariant) {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem}
    {B : Finset 𝔸} (h : RPoolStep MR c m B c' m') (π : FinPerm 𝔸) :
    RPoolStep MR (π • c) (π • m) (B.map π.toEmbedding) (π • c') (π • m') :=
  RPoolStep.proof_smul hE h π

/-- The faults of the RA pool are equivariant. -/
theorem RPoolFault.smul (hE : MR.Equivariant) {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (h : RPoolFault MR c m) (π : FinPerm 𝔸) : RPoolFault MR (π • c) (π • m) :=
  RPoolFault.proof_smul hE h π

/-- A run of the RA pool that faults has a number of steps. -/
theorem RPoolFaults.faultsIn {c : St 𝔸 S X × Views 𝔸} {m : Mem} (h : RPoolFaults MR c m) :
    ∃ n, RPoolFaultsIn MR n c m :=
  RPoolFaults.proof_faultsIn h

theorem RPoolFaultsIn.smul (hE : MR.Equivariant) (π : FinPerm 𝔸) :
    ∀ (n : ℕ) {c : St 𝔸 S X × Views 𝔸} {m : Mem}, RPoolFaultsIn MR n c m →
      RPoolFaultsIn MR n (π • c) (π • m) :=
  RPoolFaultsIn.proof_smul hE π

/-- The first step of a run of the RA pool that faults may avoid any finite set of names. -/
theorem RPoolFaultsIn.avoid (hE : MR.Equivariant) {n : ℕ} {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (h : RPoolFaultsIn MR (n + 1) c m) (F : Finset 𝔸) :
    ∃ B c' m', RPoolStep MR c m B c' m' ∧ Disjoint B F ∧ RPoolFaultsIn MR n c' m' :=
  RPoolFaultsIn.proof_avoid hE h F

end RAV

end SSA
