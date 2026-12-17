module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.Model.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/Model.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.V029ee33c.Ref

open Designated Designated.Ref Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type}
  [NomSepAlg 𝔸 W] {𝒩 : S.ThrDes} {I : Interpretation 𝔸 𝒟 W}
  {T : ThrModel I 𝒩} {Γ : Ctx S}

/-- At every environment and exit value, the assertion of the stoup is
independent of the lockset in the obligation token. -/
def LTyR.LocksetFree {l : S.LTy} (L : LTyR T.parts Γ l) : Prop :=
  ∀ γ e, NoLockset (L.at γ e)

end SSA.V029ee33c.Ref
