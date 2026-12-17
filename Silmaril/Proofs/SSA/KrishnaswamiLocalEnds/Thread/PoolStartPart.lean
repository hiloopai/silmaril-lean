module

public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolValidStart.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Thread/PoolStartPart.lean` at `f103e7f4d8610c940e6caaf04c34d377ca9d05e1`.
See the [local termination guide](../../../../../docs/ssa/ssa-v2/krishnaswami-local-ends.md).
-/

public section

universe u

namespace SSA.Vf103e7f4.Proofs

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem HasStart.of_join {pc pp : Part 𝔸 W Fml} (h : HasStart S X sem D p) (hj : Join pc pp p) :
    HasStart S X sem D pc := by
  obtain ⟨D₁, g, t, T, o, hD, hK, hF⟩ := h.quiet
  obtain ⟨z, hz⟩ := hF ⊥
  have ht : (Cfg.one T t (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p o).pool.val t = some (⊥, p) :=
    FMap.val_single_self _ _
  have ht' : (Cfg.one T t (⊥ : Tree (thrSigF 𝔸 Fml S).R X) pc o).pool.val t = some (⊥, pc) :=
    FMap.val_single_self _ _
  obtain ⟨gf, hgf⟩ := hz.join_of_thr (g := g) ht hj
  have hz' : FitsAt sem (Cfg.one T t (⊥ : Tree (thrSigF 𝔸 Fml S).R X) pc o) gf z :=
    (fitsAt_thr_iff (c := ⊥) ht' hj hgf).1 (by rw [Cfg.one_setThr]; exact hz)
  refine HasStart.any (D := ∅) (HasStart.of_start (E := Env.quiet 𝔸 W Fml X)
    (D₁ := D₁ ∪ supp pc ∪ supp gf) (q := gf) (Finset.empty_subset _) ?_ ⟨z, hz'⟩)
  exact ⟨Env.quiet_named _, Finset.mem_union_left _ (Finset.mem_union_left _ hK.id),
    hK.tbl.mono (Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_left)),
    Finset.subset_union_right.trans Finset.subset_union_left,
    fun Q hQ => (hK.tok Q hQ).trans (Finset.subset_union_left.trans Finset.subset_union_left),
    show Supports _ (gf : Part 𝔸 W Fml) from supports_iff_supp.2 Finset.subset_union_right⟩

end SC.Pool
end SSA.Vf103e7f4.Proofs
