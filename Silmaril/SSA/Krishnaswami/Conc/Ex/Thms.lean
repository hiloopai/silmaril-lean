module

public import Silmaril.SSA.Krishnaswami.Conc.Valid.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Ren.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.Ex

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Ex.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The rule `∃` of the typing with threads (notes/concurrent/proofs-safety.md, K3 (i))

The premise is safe at each witness, knowing the names of the witness.  They are forgotten: the
names known still have those of the tree and of the part (`SafeD.forget_names`).

* `CValidReg.ex`, `CValidLab.ex`.
-/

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
theorem CValidReg.ex {r : CTm T Γ l .reg} {P : CAssn T (A :: Γ)}
    (h : CValidReg L.wk r.wk P) : CValidReg L r P.ex :=
  CValidReg.proof_ex hE hW1 h

/-- The rule `∃` for a label term. -/
theorem CValidLab.ex {t : CTm T Γ l (.lab k)} {M : LTyR T.parts (A :: Γ) k}
    (h : CValidLab L.wk t.wk M) : CValidLab L t M.ex :=
  CValidLab.proof_ex hE hW1 h

end Ref

end SSA
