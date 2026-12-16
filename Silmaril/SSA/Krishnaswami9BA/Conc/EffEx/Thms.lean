module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffEx.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffValid.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Ren.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EffEx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffEx.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {Es : EffSemD16 I} {l k k' : S.LTy}
  {L : LTyRD16 T.parts Γ l} {A : S.Ty}

theorem CEffLab9BA.meet {M M' : LTyRD16 T.parts Γ k} {t : CTm9BA T Γ ξ l (.lab k)}
    (h : CEffLab9BA Es L t M) (h' : CEffLab9BA Es L t M') : CEffLab9BA Es L t (M.meet M') :=
  CEffLab9BA.proof_meet h h'

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- The rule `∃` for a region. -/
theorem CEffReg9BA.ex {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T (A :: Γ)} {δ : Fx}
    (h : CEffReg9BA Es L.wk r.wkG P δ) : CEffReg9BA Es L r P.ex δ :=
  CEffReg9BA.proof_ex hE hW1 h

/-- The rule `∃` for a label term. -/
theorem CEffLab9BA.ex {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts (A :: Γ) k}
    (h : CEffLab9BA Es L.wk t.wkG M) : CEffLab9BA Es L t M.ex :=
  CEffLab9BA.proof_ex hE hW1 h

/-- The effect clause of `fix↓`. -/
theorem CEffLab9BA.fixTotal {O : S.Ty} {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts (O :: Γ) k'}
    {s : CTm9BA T Γ ξ l (.lab k)} {t : CTm9BA T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (hs : CEffLab9BA Es L s K) (ht : CEffLab9BA Es (.prod K.wk (M.lower ρ hρ)) t.wkG M) :
    CEffLab9BA Es L (.fix s t) M.ex :=
  CEffLab9BA.proof_fixTotal hE hW1 ρ hρ hs ht

end Ref

end SSA
