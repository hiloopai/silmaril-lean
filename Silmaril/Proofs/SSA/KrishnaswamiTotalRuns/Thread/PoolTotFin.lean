module

public import Silmaril.SSA.KrishnaswamiTotalRuns.Thread.PoolTotFin.Defs

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/PoolTotFin.lean
   Revision 2a6dc9b04c26ee5d743c6330178da0673a4bf605. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

theorem GoodTot.proof_not_stepsInf {E : Env 𝔸 W Fml X} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {Rk : 𝔸 → Ordinal.{u}} (hG : GoodTot M sem lvl u.1 u.2.1 Rk) :
    ¬ (sys M sem E).StepsInf u := by
  refine Sys.not_stepsInf (S := sys M sem E)
    (WellFounded.cutExpand (hr := (wellFounded_lt : WellFounded fun a b : Ordinal.{u} => a < b)))
    (fun μ v => ∃ Rk : 𝔸 → Ordinal.{u}, GoodTot M sem lvl v.1 v.2.1 Rk ∧
      v.2.1.pool.dom.val.map Rk = μ) ?_ ?_ ?_ ⟨Rk, hG, rfl⟩
  · rintro μ ⟨D, σ, q⟩ ⟨Rk, hG, -⟩ ⟨t, p, ht⟩
    obtain ⟨Q, Sp, D₀, m, O, -, hs⟩ := hG t _ p ht
    obtain ⟨β, -, hF⟩ := Machine.safeDTO_iffRev.1 hs
    exact hF.bot rfl trivial
  · rintro μ v v' ⟨Rk, hG, rfl⟩ hs
    cases hs with
    | mk hFz hst hdis =>
      obtain ⟨Rk', hG', hcut⟩ := hG.step hFz hst (hdis.mono_right Finset.subset_union_left)
      exact ⟨_, hcut, Rk', hG'.mono Finset.subset_union_left, rfl⟩
  · rintro μ v b v' ⟨Rk, hG, rfl⟩ hm
    cases hm with
    | mk _ _ hmv _ _ =>
      refine ⟨_, Relation.ReflTransGen.refl, Rk, (hG.move hmv).mono
        (Finset.subset_union_left.trans Finset.subset_union_left), ?_⟩
      show Multiset.map Rk _ = Multiset.map Rk _
      rw [hmv.pool_eq]

end Pool

end SSA
