module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.6, 4.12
at `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
Silmaril adapts his SC `Thread/PoolClosed3–6` simulation to validity on runs.
-/

@[expose] public section

namespace SSA.Refinement.ClosedOutcomes

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- A scheduler configuration and a pool with its parts at the same machine state.
The invariant ranges only over continuations of this run in the fixed frame.
The return post is checked on the pool side and is never permuted. -/
structure Related (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (t₀ : 𝔸) (g : Part 𝔸 W Fml) (D : Finset 𝔸)
    (σs : St 𝔸 S X) (w : W) (σ : Cfg 𝔸 S W Fml X) : Prop where
  corr : Corr t₀ D σs σ
  whole : ∃ τ : Tok 𝔸 Fml, FitsAt sem σ g (w, τ)
  future : ∀ {B D' σ'}, RunG M sem g D σ B D' σ' →
    OkAt M sem Post (fun _ => ∅) t₀ D' σ' ∧
      ∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑D' : Set 𝔸) c
  runs : ∀ τ : Tok 𝔸 Fml, FitsAt sem σ g (w, τ) → τ.2.2.dom ⊆ D

end SSA.Refinement.ClosedOutcomes
