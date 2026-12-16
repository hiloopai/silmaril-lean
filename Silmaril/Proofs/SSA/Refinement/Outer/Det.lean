module

public import Silmaril.SSA.Refinement.Outer.Segment.Thms
public import Silmaril.SSA.Refinement.Guarded.Thms
import Silmaril.SSA.KrishnaswamiSyntax.Conc.LePool.Thms
import Silmaril.SSA.Refinement.TypedEndpoints.Thms

/-!
# The outer determinacy rule on SC regions

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

namespace Proofs

variable (H : Conditions I) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L Ld Lt : LTyR T.parts Γ l} {r t : CTm T Γ ξ l .reg} {P : CAssn T Γ} {δ : Fx}

theorem det_of_choice (ht : CValidRegT Lt t P) (eff : CEffReg H.eff Ld t P δ)
    (det : δ.has .det) (eq : CEqReg (H.outer T) L (CTm.choice r t) t P) :
    CEqReg (H.outer T) L r t P := by
  have vr := (cValidReg_choice_iff.mp eq.left).1
  intro γ q hq D hg hp
  have he := Model.mt_equivariant (I := I) H.equivariant
  have hi := Model.mt_noInvent (I := I) H.noInvent H.support
  have hM := Model.mt_persAct (I := I) H.localAct H.support
  obtain ⟨ch, vt, cmp⟩ := eq γ q hq D hg hp
  have sr := (vr γ q hq D hg hp).names H.equivariant H.support hg hp
  have take := NoFault.of_observations (TypedEndpoints.order_of_cut H.support he hi T.sem_smul
    H.progress (safeD_univ sr) (safeD_univ ch) (refNom_cut_choice r t γ D q.1.1))
  have le := take.trans cmp.1
  have pi := eff .det det γ q hq D hg hp
  exact ⟨sr, vt, le, Outer.reverse H.support he hi hM T.sem_smul H.progress
    (Machine.supp_fst_sub hp) (safeD_univ vt) (Machine.PiSafeRev.unfold pi).seg
    (Machine.PiSafeRev.ends_exits pi fun _ _ _ h => thrGen_det h)
    (CValidRegT.not_diverges_cut H.equivariant H.noInvent H.support ht hq hg hp) le⟩

end Proofs

end Ref.Guarded

end SSA.Interpreted
