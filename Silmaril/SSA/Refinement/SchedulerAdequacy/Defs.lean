module

public import Silmaril.SSA.Krishnaswami.Thread.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms
public import Silmaril.SSA.Refinement.Outbox.Transfer
public import Silmaril.SSA.ThreadLaws.ChildStops.Thms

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

/-- Only the annotated trees need support to lift steps. The support of a
resource need not survive splitting. -/
def TreeNames (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) : Prop :=
  ∀ t c p, σ.pool.val t = some (c, p) → Supports (↑D : Set 𝔸) c

/-- Only the principal returns along finite runs in this one stationary frame. -/
def PrincipalAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (t₀ : 𝔸)
    (g : Part 𝔸 W Fml) (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (k : Part 𝔸 W Fml) : Prop :=
  ∀ B K ρ, RunG M sem g D (Cfg.closed t₀ c k) B K ρ → ρ.out.dom ⊆ {t₀}

end SSA.Refinement.SchedulerAdequacy
