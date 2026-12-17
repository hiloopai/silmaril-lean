module

public import Silmaril.SSA.KrishnaswamiLocalEnds.Thread.PoolStartPart.Thms

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Thread/PoolStartPart.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

public section

universe u

namespace SSA.V5f8fd950.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

theorem HasStart.proof_of_thr {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {σ : Cfg 𝔸 S W Fml X}
    {q : E.Q} {D₀ D₁ : Finset 𝔸} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hK : Known E D₁ σ q) (hfit : Fits sem σ (E.part q)) (ht : σ.pool.val t = some (c, p)) :
    HasStart S X sem D₀ p := by
  obtain ⟨g₁, -, hF₁, -⟩ := replace_start ht hfit
  obtain ⟨h1, -, h3⟩ := Cfg.supports_thr hK.pool ht
  refine HasStart.any (D := ∅) (HasStart.of_start (E := SSA.Pool.Env.quiet 𝔸 W Fml X)
    (D₁ := D₁ ∪ supp g₁) (q := g₁) (Finset.empty_subset _) ?_ hF₁)
  refine ⟨SSA.Pool.Env.quiet_named _, Finset.mem_union_left _ h1,
    (Cfg.supports_tbl hK.pool).mono (Finset.coe_subset.2 Finset.subset_union_left),
    h3.trans Finset.subset_union_left, fun Q hQ => ?_,
    show Supports _ (g₁ : Part 𝔸 W Fml) from supports_iff_supp.2 Finset.subset_union_right⟩
  exact ((Cfg.supports_tok hK.pool hQ).2).trans Finset.subset_union_left

end SSA.V5f8fd950.SC.Pool
