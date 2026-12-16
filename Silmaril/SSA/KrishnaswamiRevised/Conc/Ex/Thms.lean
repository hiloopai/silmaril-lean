module

public import Silmaril.SSA.Krishnaswami.Conc.Ex.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Assn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.Ex

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Ex.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {A : S.Ty}

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- The rule `∃` for a region. -/
theorem CValidRegRev.ex {r : CTm T Γ l .reg} {P : CAssn T (A :: Γ)}
    (h : CValidRegRev L.wk r.wk P) : CValidRegRev L r P.ex :=
  CValidRegRev.proof_ex hE hW1 h

/-- The rule `∃` for a label term. -/
theorem CValidLabRev.ex {t : CTm T Γ l (.lab k)} {M : LTyR T.parts (A :: Γ) k}
    (h : CValidLabRev L.wk t.wk M) : CValidLabRev L t M.ex :=
  CValidLabRev.proof_ex hE hW1 h

end Ref

end SSA
