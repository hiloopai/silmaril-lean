module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPool.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPool.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLeD16 T)

theorem proof_ceqReg_ofPool_iffD16 {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg}
    {P : CAssnD16 T Γ} :
    CEqRegD16 (EqSemD16.ofPool T hE hI hW1 hL hdag) L r r' P ↔
      CValidRegD16 L r P ∧ CValidRegD16 L r' P ∧ PoolEqAtD16 r r' P := by
  constructor
  · intro h
    exact ⟨h.left, h.right, fun γ q hq D hD hqD =>
      ⟨(h γ q hq D hD hqD).2.2.1.shows, (h γ q hq D hD hqD).2.2.2.shows⟩⟩
  · rintro ⟨h, h', hp⟩ γ q hq D hD hqD
    have s := (h γ q hq D hD hqD).names hE hW1 hD hqD
    have s' := (h' γ q hq D hD hqD).names hE hW1 hD hqD
    exact ⟨s, s', ⟨safeD_univD16 s, safeD_univD16 s', (hp γ q hq D hD hqD).1⟩,
      ⟨safeD_univD16 s', safeD_univD16 s, (hp γ q hq D hD hqD).2⟩⟩

theorem proof_sat_ofPool_iffD16 {Es : EffSemD16 I} {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T} {b : Bool} :
    (EqSemD16.ofPool T hE hI hW1 hL hdag).Sat Es 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ},
        CLawD16 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidRegD16 L r P → CValidRegD16 L r' P →
        PoolEqAtD16 r r' P := by
  constructor
  · intro h Γ l L r r' P hl hv hv'
    exact ((proof_ceqReg_ofPool_iffD16 hE hI hW1 hL hdag).1 (h hl hv hv')).2.2
  · intro h Γ l L r r' P hl hv hv'
    exact (proof_ceqReg_ofPool_iffD16 hE hI hW1 hL hdag).2 ⟨hv, hv', h hl hv hv'⟩

end Laws

end Ref

end SSA
