module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClRo.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/SoundRunsOrder.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

@[expose] public section

namespace SSA.V029ee33c.Ref

open Designated Designated.Ref Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- The total read-only rule requires lockset independence of every exit.
It strengthens by an invariant, adds a frame and sequences an arbitrary effect. -/
def SafeRel.RoInvTotAtR (R : Designated.Ref.SafeRel T) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P F' F : CAssn T Γ}
    {r : CTm T Γ ξ l .reg} {δ : Fx}, R.ValidReg L r P → V4b3f8f5b.SC.CEffRegR L r P δ → δ.ro →
    LTyR.LocksetFree L → ∀ φ : Fx, R.ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F)

end SSA.V029ee33c.Ref
