module

public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.EqPoolRunsFork.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Thread/PoolLawGoals.lean` at
`aa55df56b101537cecd84b3411535fad12ca07fb`.
See the [hereditary soundness guide](../../../../../docs/ssa/ssa-v2/krishnaswami-total-sound.md).
-/

@[expose] public section

namespace SSA.Vaa55df56

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- At each satisfying part and name bound, the region has an original total triple.
The level function, return and stop posts, ceiling and lockset may depend on that instance. -/
def CTotEnds {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    ∃ (lvl : T.Fml → ℕ) (Q : PostT 𝔸 W T.Fml (I.lab l)) (Sp : PostP 𝔸 W T.Fml) (m : WithTop ℕ)
      (O : Finset ℕ), I.Mt.SafeDTotRev True T.sem lvl Q Sp D (r.den γ) q.1 m O

end Ref
end SSA.Vaa55df56
