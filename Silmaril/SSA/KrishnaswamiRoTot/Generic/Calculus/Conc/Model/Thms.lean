module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.Model.Defs

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/Model.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.V029ee33c.Ref

open Designated Designated.Ref Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type}
  [NomSepAlg 𝔸 W] {𝒩 : S.ThrDes} {I : Interpretation 𝔸 𝒟 W}
  {T : ThrModel I 𝒩} {Γ : Ctx S}

/-- Reindexing keeps the condition. It is at each environment.  Substitution (`LTyR.substS`) is
a case. -/
theorem LTyR.LocksetFree.map {Δ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
    (f : I.env Δ → I.env Γ) (hf : ∀ (π : FinPerm 𝔸) δ, f (π • δ) = π • f δ)
    (hL : LTyR.LocksetFree L) : LTyR.LocksetFree (L.map (I := T.parts) f hf) := fun δ e => by
  rw [Designated.Ref.LTyR.at_map]
  exact hL (f δ) e

/-- A lockset-free stoup type beside a lockset-free assertion. -/
theorem LTyR.LocksetFree.star {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
    (hL : LTyR.LocksetFree L) (hF : F.LocksetFree) : LTyR.LocksetFree (L.star F) := fun γ e => by
  rw [Designated.Ref.LTyR.at_star]
  exact (hL γ e).star (hF γ)

end SSA.V029ee33c.Ref
