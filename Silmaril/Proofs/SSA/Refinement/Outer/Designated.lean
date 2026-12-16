module

public import Silmaril.SSA.Refinement.Outer.Progress.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LePool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqDetLe.Thms

/-!
# Determinacy for the designated equations of pools

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
  (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.Mt.step a w ≠ some ∅)
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L Ln Lt Ld : LTyR T.parts Γ l}
  {r t : CTm T Γ ξ l .reg} {P : CAssn T Γ} {δ δ' : Fx}

include h0

namespace Proofs

theorem det_pool_runs (low : CEffReg (EffSem.std he hi hw hl) Ln r P δ) (nb : δ.has .nb)
    (ht : CValidRegT Lt t P) (high : CEffReg (EffSem.std he hi hw hl) Ld t P δ') (dt : δ'.has .det)
    (eq : CEqReg (EqSem.pool T he hi hw hl) L (CTm.choice r t) t P) :
    CEqReg (EqSem.pool T he hi hw hl) L r t P ∧
    ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.EquivRet I.Mt T.sem D (r.den γ) (t.den γ) q.1 := by
  obtain ⟨vr, vt, le⟩ := (ceqReg_pool_le_iff' he hi hw hl).mp eq
  have both : ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.EquivRet I.Mt T.sem D (r.den γ) (t.den γ) q.1 := by
    intro γ q hq D hg hp
    exact Outer.runs_of_four hw (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
      (Model.mt_persAct hl hw) T.sem_smul h0 (Machine.supp_fst_sub hp) (le γ q hq D hg hp)
      (low .nb nb γ q hq D hg hp) (high .det dt γ q hq D hg hp)
      (CValidRegT.not_diverges_cut he hi hw ht hq hg hp)
  refine ⟨(ceqReg_pool_iff he hi hw hl).mpr ⟨vr, vt, fun γ q hq D hg hp => ?_⟩, both⟩
  have cmp := both γ q hq D hg hp
  exact ⟨cmp.1.shows, cmp.2.shows⟩

end Proofs

end Ref.Guarded

end SSA.Designated
