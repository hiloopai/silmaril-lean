module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPool.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPool.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLeRev T)

theorem proof_ceqReg_ofPool_iffRev {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
    {P : CAssn T Γ} :
    CEqRegRev (EqSemRev.ofPool T hE hI hW1 hL hdag) L r r' P ↔
      CValidRegRev L r P ∧ CValidRegRev L r' P ∧ PoolEqAt r r' P := by
  constructor
  · intro h
    exact ⟨h.left, h.right, fun γ q hq D hD hqD =>
      ⟨(h γ q hq D hD hqD).2.2.1.shows, (h γ q hq D hD hqD).2.2.2.shows⟩⟩
  · rintro ⟨h, h', hp⟩ γ q hq D hD hqD
    have s := (h γ q hq D hD hqD).names hE hW1 hD hqD
    have s' := (h' γ q hq D hD hqD).names hE hW1 hD hqD
    exact ⟨s, s', ⟨safeD_univRev s, safeD_univRev s', (hp γ q hq D hD hqD).1⟩,
      ⟨safeD_univRev s', safeD_univRev s, (hp γ q hq D hD hqD).2⟩⟩

theorem proof_sat_ofPool_iffRev {Es : EffSem I} {𝓔 : CEffAlgRev T} {Ax : CAx T} {b : Bool} :
    (EqSemRev.ofPool T hE hI hW1 hL hdag).Sat Es 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ},
        CLawRev 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidRegRev L r P → CValidRegRev L r' P →
        PoolEqAt r r' P := by
  constructor
  · intro h Γ l L r r' P hl hv hv'
    exact ((proof_ceqReg_ofPool_iffRev hE hI hW1 hL hdag).1 (h hl hv hv')).2.2
  · intro h Γ l L r r' P hl hv hv'
    exact (proof_ceqReg_ofPool_iffRev hE hI hW1 hL hdag).2 ⟨hv, hv', h hl hv hv'⟩

end Laws

end Ref

end SSA
