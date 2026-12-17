module

public import Silmaril.SSA.RunEffects.Typing.Thms
import Silmaril.Proofs.SSA.RunEffects.Invariant

/-! Both clauses of read-only invariance on runs, using Neel Krishnaswami's
lockset condition and Silmaril's frame theorem for run refinement. -/

public section

namespace SSA.RunEffects

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P F' F : CAssn T Γ} {δ : Fx}

/-- Preserve the invariant, add a separating frame and check every destination effect. -/
theorem Reg.roInv (hw : NomSepAlg.W1 A W)
    (lk : (∀ γ, NoLockset (F'.sat γ)) ∨ ∀ γ e, NoLockset (L.at γ e))
    (h : Reg .part L r P δ) (ro : δ.ro) (φ : Fx) :
    Reg .part (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) :=
  Proofs.roInv hw lk h ro φ

end SSA.RunEffects
