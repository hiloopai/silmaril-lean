module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPool.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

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

theorem Graded.proof_sat_ofPool_iff {Es : EffSemD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T} {b : Bool} :
    (EqSemD16.ofPool T hE hI hW1 hL hdag).SatGraded Es 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg}
          {P : CAssnD16 T Γ},
        Graded.CLaw 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidReg9BA L r P → CValidReg9BA L r' P →
        PoolEqAt9BA r r' P := by
  constructor
  · intro h Γ ξ l L r r' P hl hv hv'
    exact ((ceqReg_ofPool_iff9BA hE hI hW1 hL hdag).1 (h hl hv hv')).2.2
  · intro h Γ ξ l L r r' P hl hv hv'
    exact (ceqReg_ofPool_iff9BA hE hI hW1 hL hdag).2 ⟨hv, hv', h hl hv hv'⟩

end Laws

end Ref

end SSA
