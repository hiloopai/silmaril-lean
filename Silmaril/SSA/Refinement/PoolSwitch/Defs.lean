module

public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolRLaw.Thms

/-!
# The historical double-acquisition law on runs

A Silmaril supplement to Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/refinement.md` §4.14 at
`a441ece4e35d27052668bcae6e5d6c80b7911760`.
See `NOTICES/KrishnaswamiSSA` for the original pin and credits.
-/

@[expose] public section

namespace SSA.Designated.Ref.PoolSwitch

open _root_.SSA.Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
  {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- On the common validity domain, exchanging two acquisitions preserves run observations.
The variables may coincide. There is no restriction on the shares of the locks. -/
def ValidSwaps (T : ThrModel I.toInterpretation 𝒩) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
    (v w : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg),
    CValidReg L (.acquire v (.acquire w r)) P →
    CValidReg L (.acquire w (.acquire v r)) P →
    PoolEqAtR (.acquire v (.acquire w r)) (.acquire w (.acquire v r)) P

end SSA.Designated.Ref.PoolSwitch
