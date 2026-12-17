module

public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Conc.EqPoolRunsLaw.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Return.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsTot.lean
   Revision 3a3081d7765744e3923f6407a11dfff9a05bec73.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-pool-total.md. -/

public section

namespace SSA.Designated.Ref

open _root_.SSA.Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem _root_.SSA.Ref.proof_td_roEndsTot {𝓔 : CEffAlg T} : RoEndsTot T 𝓔 := by
  intro Γ ξ A P Q c ε₀ hd hro γ q hq D hD hqD X _ hs
  obtain ⟨m, O, ha⟩ := _root_.SSA.Ref.exists_allows (q : LPart 𝔸 W T.Fml).2
  have ht : CValidRegT (.arr A Q Fx.one) c P := hd.1
  exact Pool.RoR.ends_of_tot hs.cast (ht γ q hq D hD hqD m O ha)
    (hd.2 .ro (𝓔.has_fx.2 hro) γ q hq D hD hqD).2

end SSA.Designated.Ref
