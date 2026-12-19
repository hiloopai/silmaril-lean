module

public import Silmaril.SSA.Refinement.UniformSwap.RankOpen.Defs
public import Silmaril.SSA.Refinement.UniformSwap.RankOrdinal.Thms
import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankMaximum

/-! Mark tests under changes of reservation in Neel Krishnaswami's
SSA-v2 pool semantics. See [the notice](../../../../../NOTICES/KrishnaswamiSSA/README.md)
and [the guide](../../../../../docs/ssa/ssa-v2/comparisons/loop-total-round.md). -/

public section
universe u
namespace SSA.Pool.UniformSwap.ExactHistory
open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
  (hsem : ∀ (π : FinPerm 𝔸) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))

/-- Mark tests order all states of a system. -/
theorem demand_total {V : Type u} (U : Sys V) (s t : V) :
    Sys.MarkRank.Below U s U t ∨ Sys.MarkRank.Below U t U s :=
  Proofs.demand_total U s t

include hW hE hsem in
/-- A change of reservation preserves attainable mark tests. -/
theorem known_below (kn : Known E D σ q) (U : Finset 𝔸) :
    Sys.MarkRank.Below (sys M sem E) (D, σ, q) (sys M sem E) (U, σ, q) :=
  Proofs.known_below hW hE hsem kn U

end SSA.Pool.UniformSwap.ExactHistory
