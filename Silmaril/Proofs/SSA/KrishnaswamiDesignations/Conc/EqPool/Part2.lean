module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPool.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPool.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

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
  (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLe T)

theorem proof_ceqReg_ofPool_iff {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} :
    CEqReg (EqSem.ofPool T hE hI hW1 hL hdag) L r r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAt r r' P := by
  constructor
  · intro h
    exact ⟨h.left, h.right, fun γ q hq D hD hqD =>
      ⟨(h γ q hq D hD hqD).2.2.1.shows, (h γ q hq D hD hqD).2.2.2.shows⟩⟩
  · rintro ⟨h, h', hp⟩ γ q hq D hD hqD
    have s := (h γ q hq D hD hqD).names hE hW1 hD hqD
    have s' := (h' γ q hq D hD hqD).names hE hW1 hD hqD
    exact ⟨s, s', ⟨safeD_univ s, safeD_univ s', (hp γ q hq D hD hqD).1⟩,
      ⟨safeD_univ s', safeD_univ s, (hp γ q hq D hD hqD).2⟩⟩

theorem proof_sat_ofPool_iff {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool} :
    (EqSem.ofPool T hE hI hW1 hL hdag).Sat Es 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
          {P : CAssn T Γ},
        CLaw 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidReg L r P → CValidReg L r' P →
        PoolEqAt r r' P := by
  constructor
  · intro h Γ ξ l L r r' P hl hv hv'
    exact ((proof_ceqReg_ofPool_iff hE hI hW1 hL hdag).1 (h hl hv hv')).2.2
  · intro h Γ ξ l L r r' P hl hv hv'
    exact (proof_ceqReg_ofPool_iff hE hI hW1 hL hdag).2 ⟨hv, hv', h hl hv hv'⟩

end Laws

end Ref

end SSA.Designated
