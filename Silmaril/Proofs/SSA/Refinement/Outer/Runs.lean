module

public import Silmaril.SSA.Refinement.Outer.Designated.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms

/-! Recover the fifth observation from Silmaril’s `det_pool_runs` for
Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref _root_.SSA.Designated.SC Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Ref.Guarded.Proofs

variable {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
  (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L Ln Lt Ld : LTyR T.parts Γ l}
  {r t : CTm T Γ ξ l .reg} {P : CAssn T Γ} {δ δ' : Fx}

include h0

theorem det_poolR_of_pool (low : CEffReg (EffSem.std he hi hw hl) Ln r P δ) (nb : δ.has .nb)
    (ht : CValidRegT Lt t P) (high : CEffReg (EffSem.std he hi hw hl) Ld t P δ') (dt : δ'.has .det)
    (eq : CEqReg (EqSem.pool T he hi hw hl) L (CTm.choice r t) t P) :
    CEqReg (EqSem.poolR T he hi hw hl) L r t P := by
  obtain ⟨four, both⟩ := det_pool_runs he hi hw hl (Model.mt_not_blocked h0) low nb ht high dt eq
  obtain ⟨vr, vt, _⟩ := (ceqReg_pool_iff he hi hw hl).mp four
  refine (ceqReg_poolR_iff he hi hw hl).mpr ⟨vr, vt, ?_⟩
  intro γ q hq D hg hp
  obtain ⟨rt, tr⟩ := both γ q hq D hg hp
  exact ⟨⟨rt.shows, rt.stuck⟩, ⟨tr.shows, tr.stuck⟩⟩

end Ref.Guarded.Proofs

end SSA.Designated
