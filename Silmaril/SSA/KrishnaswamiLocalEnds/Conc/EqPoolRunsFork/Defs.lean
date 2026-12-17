module

public import Silmaril.SSA.KrishnaswamiTotalSound.Thread.PoolLawGoals.Defs

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Conc/EqPoolRunsFork.lean` at `f103e7f4d8610c940e6caaf04c34d377ca9d05e1`.
See the [local termination guide](../../../../../docs/ssa/ssa-v2/krishnaswami-local-ends.md).
-/

@[expose] public section

namespace SSA.Vf103e7f4

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- At every satisfying part with a fitting start, the region admits an original
total triple. Its level function, two posts, ceiling and lockset can depend on the instance. -/
def CTotEndsS {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    Pool.HasStart I.sig (I.lab l) T.sem D q.1 →
    ∃ (lvl : T.Fml → ℕ) (Q : PostT 𝔸 W T.Fml (I.lab l)) (Sp : PostP 𝔸 W T.Fml) (m : WithTop ℕ)
      (O : Finset ℕ), I.Mt.SafeDTotRev True T.sem lvl Q Sp D (r.den γ) q.1 m O

end Ref
end SSA.Vf103e7f4
