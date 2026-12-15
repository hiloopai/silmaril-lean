module

public import Silmaril.SSA.Krishnaswami.Par.SpawnEquiv.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.SpawnEquiv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/SpawnEquiv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

attribute [local instance] instNominalPUnit

namespace Sched

omit [Infinite 𝔸] in
theorem smul_lift (π : FinPerm 𝔸) (c : Tree S.R X) :
    π • (lift 𝔸 c : Tree S.R (X × Th 𝔸 S)) = lift 𝔸 (π • c) :=
  proof_smul_lift π c

omit [Infinite 𝔸] in
theorem smul_spawnR (π : FinPerm 𝔸) (t : Tree S.R PUnit.{u + 1}) :
    π • (spawnR 𝔸 t : Tree S.R (PUnit.{u + 1} × Th 𝔸 S)) = spawnR 𝔸 (π • t) :=
  proof_smul_spawnR π t

omit [Infinite 𝔸] in
theorem smul_close (π : FinPerm 𝔸) (c : Tree S.R (X × Th 𝔸 S)) :
    π • (close c : Tree S.R X) = close (π • c) :=
  proof_smul_close π c

variable (𝒮 : M.Sched)

theorem smul_seqS (π : FinPerm 𝔸) (c : Tree S.R (X × Th 𝔸 S))
    (k : X → Tree S.R (Y × Th 𝔸 S)) :
    π • 𝒮.seqS c k = 𝒮.seqS (π • c) fun x => π • k (π⁻¹ • x) :=
  proof_smul_seqS 𝒮 π c k

theorem smul_pairTh (π : FinPerm 𝔸) (p : (X × Th 𝔸 S) × (Y × Th 𝔸 S)) :
    π • 𝒮.pairTh p = 𝒮.pairTh (π • p) :=
  proof_smul_pairTh 𝒮 π p

theorem smul_joinP (π : FinPerm 𝔸) (c₁ : Tree S.R (X × Th 𝔸 S))
    (c₂ : Tree S.R (Y × Th 𝔸 S)) : π • 𝒮.joinP c₁ c₂ = 𝒮.joinP (π • c₁) (π • c₂) :=
  proof_smul_joinP 𝒮 π c₁ c₂

end Sched

/-! ## Two rules -/

/-- The frame rule for a region that spawns: the frame goes to the result. -/
theorem Safe.frameS {I : Set W} {D : Finset 𝔸} {c : Tree S.R (X × Th 𝔸 S)} {h f k : W}
    {Q : Finset 𝔸 → Set (X × W)} {F : Set W} (hf : f ∈ F)
    (s : M.Safe I D c h (spawnPost M I Q)) (hj : Join h f k) :
    M.Safe I D c k (spawnPost M I fun D => starPost (Q D) F) :=
  Safe.proof_frameS hf s hj

/-- The rule of `par` for two regions that spawn: the results have their parts, and the
threads of both are one thread. -/
theorem Safe.joinP (𝒮 : M.Sched) {I : Set W} {D : Finset 𝔸} {c₁ : Tree S.R (X × Th 𝔸 S)}
    {c₂ : Tree S.R (Y × Th 𝔸 S)} {h₁ h₂ k : W} {Q₁ : Finset 𝔸 → Set (X × W)}
    {Q₂ : Finset 𝔸 → Set (Y × W)} (hQ₁ : Monotone Q₁) (hQ₂ : Monotone Q₂)
    (s₁ : M.Safe I D c₁ h₁ (spawnPost M I Q₁)) (s₂ : M.Safe I D c₂ h₂ (spawnPost M I Q₂))
    (hj : Join h₁ h₂ k) :
    M.Safe I D (𝒮.joinP c₁ c₂) k (spawnPost M I fun D => parPost 𝔸 (Q₁ D) (Q₂ D)) :=
  Safe.proof_joinP 𝒮 hQ₁ hQ₂ s₁ s₂ hj

end Machine

end SSA
