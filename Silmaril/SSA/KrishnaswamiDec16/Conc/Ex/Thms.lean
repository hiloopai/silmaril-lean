module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.Ex.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Valid.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Ren.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.Ex

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Ex.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
  {A : S.Ty}

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- The rule `∃` for a region. -/
theorem CValidRegD16.ex {r : CTmD16 T Γ l .reg} {P : CAssnD16 T (A :: Γ)}
    (h : CValidRegD16 L.wk r.wk P) : CValidRegD16 L r P.ex :=
  CValidRegD16.proof_ex hE hW1 h

/-- The rule `∃` for a label term. -/
theorem CValidLabD16.ex {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts (A :: Γ) k}
    (h : CValidLabD16 L.wk t.wk M) : CValidLabD16 L t M.ex :=
  CValidLabD16.proof_ex hE hW1 h

end Ref

end SSA
