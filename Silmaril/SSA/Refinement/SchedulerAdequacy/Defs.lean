module

public import Silmaril.SSA.Krishnaswami.Thread.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms
public import Silmaril.SSA.Refinement.LocalOutcomes.Compatibility.Thms

/-! # SC scheduler adequacy from run validity

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.6, 4.12,
revision `5f29657e4c03b9bd407e591ba9a912bad3c82c35`.
New Silmaril invariant for Krishnaswami's two pool semantics. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Refinement.SchedulerAdequacy

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

/-- The only validity clauses needed for correspondence, restricted to finite prefixes
beside the one stationary part. Return values and parts are unrestricted. -/
def ValidPrefixes (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (t₀ : 𝔸)
    (g : Part 𝔸 W Fml) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) : Prop :=
  ∀ B D' σ', RunG M sem g D σ B D' σ' →
    ¬ LFault M sem D' σ' ∧ ∀ t x p, σ'.out.val t = some (x, p) → t = t₀

/-- Only the annotated trees need support to lift steps. The support of a
resource need not survive splitting. -/
def TreeNames (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) : Prop :=
  ∀ t c p, σ.pool.val t = some (c, p) → Supports (↑D : Set 𝔸) c

/-- Krishnaswami's scheduler correspondence with run conditions in place of
coinductive safety for every live thread. -/
structure Match (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (t₀ : 𝔸)
    (g : Part 𝔸 W Fml) (D : Finset 𝔸) (σs : St 𝔸 S X) (w : W) (σ : Cfg 𝔸 S W Fml X) : Prop where
  corr : Corr t₀ D σs σ
  whole : ∃ τ : Tok 𝔸 Fml, FitsAt sem σ g (w, τ)
  names : TreeNames D σ
  valid : ValidPrefixes M sem t₀ g D σ
  runs : ∀ τ : Tok 𝔸 Fml, FitsAt sem σ g (w, τ) → τ.2.2.dom ⊆ D

end SSA.Refinement.SchedulerAdequacy
