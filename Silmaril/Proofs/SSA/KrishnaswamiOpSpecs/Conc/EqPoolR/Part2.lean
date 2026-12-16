module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolR.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

theorem proof_ceqReg_poolR_iff {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    CEqReg (EqSem.poolR T hE hI hW1 hL) L r r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAtR r r' P := by
  constructor
  · intro h
    exact ⟨h.left, h.right, fun γ q hq D hD hqD =>
      ⟨⟨(h γ q hq D hD hqD).2.2.1.shows, (h γ q hq D hD hqD).2.2.1.stuck⟩,
        ⟨(h γ q hq D hD hqD).2.2.2.shows, (h γ q hq D hD hqD).2.2.2.stuck⟩⟩⟩
  · rintro ⟨h, h', hp⟩ γ q hq D hD hqD
    have s := (h γ q hq D hD hqD).names hE hW1 hD hqD
    have s' := (h' γ q hq D hD hqD).names hE hW1 hD hqD
    exact ⟨s, s',
      Pool.LeR.of_leS (fun _ _ _ => subset_rfl)
        ⟨safeD_univ s, safeD_univ s', (hp γ q hq D hD hqD).1.1⟩ (hp γ q hq D hD hqD).1.2,
      Pool.LeR.of_leS (fun _ _ _ => subset_rfl)
        ⟨safeD_univ s', safeD_univ s, (hp γ q hq D hD hqD).2.1⟩ (hp γ q hq D hD hqD).2.2⟩

theorem proof_sat_poolR_iff {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool} :
    (EqSem.poolR T hE hI hW1 hL).Sat Es 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
          {P : CAssn T Γ},
        CLaw 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidReg L r P → CValidReg L r' P →
        PoolEqAtR r r' P := by
  constructor
  · intro h Γ ξ l L r r' P hl hv hv'
    exact ((proof_ceqReg_poolR_iff hE hI hW1 hL).1 (h hl hv hv')).2.2
  · intro h Γ ξ l L r r' P hl hv hv'
    exact (proof_ceqReg_poolR_iff hE hI hW1 hL).2 ⟨hv, hv', h hl hv hv'⟩

end Laws

end Ref

end SSA.Designated
