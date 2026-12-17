module

public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.EffRConv.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Conc/DetOrder.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-det-order.md. -/

public section

namespace SSA.V4b3f8f5b.SC

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- Krishnaswami's determinacy rule for equality of pools on runs, assuming (C).
(I0) supplies the refinement of a choice by its left branch. -/
theorem EqSemRuns.proof_pool_detSoundOrder (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hC : Pool.DetConv I.Mt T.sem) :
    EqSemRuns.DetSoundOrder (EqSemRuns.pool T hE hI hW1 hL) := by
  intro Γ ξ l L P r r' δ δ' hv _ _ ht he' hdet _ heq γ q hq D hD hqD
  obtain ⟨-, hvr', hle, -⟩ := heq γ q hq D hD hqD
  have hvr := scRuns_validReg.1 hv γ q hq D hD hqD
  have hvr1 : Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (r.den γ) q.1 :=
    Pool.ValidRuns.conseq hvr (fun _ _ _ => trivial) fun _ => subset_rfl
  have h1 : Pool.LeRet I.Mt T.sem D (r.den γ) ((CTm.choice r r').den γ) q.1 :=
    ⟨hvr1, hle.valid,
      Pool.ShowsLeS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
        (supports_denD r γ hD) (supports_denD (CTm.choice r r') γ hD)
        (refNom_cut_choice r r' γ D q.1.1),
      Pool.ShowsStuckS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
        (Model.mt_not_blocked hnb) hvr1 (supports_denD (CTm.choice r r') γ hD)
        (refNom_cut_choice r r' γ D q.1.1)⟩
  have h2 : Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 := h1.trans hle
  obtain ⟨m, O, ha⟩ := SSA.Ref.exists_allows (q : LPart 𝔸 W T.Fml).2
  have h3 : Pool.LeRet I.Mt T.sem D (r'.den γ) (r.den γ) q.1 :=
    hC hqD h2 (he' .det hdet γ q hq D hD hqD).2 fun E D₁ T' t o q' hDD =>
      (ht γ q hq D hD hqD m O ha).not_div hDD T' t o q'
  exact ⟨Pool.ValidRuns.names hW1 hvr, hvr', h2, h3⟩

end SSA.V4b3f8f5b.SC
