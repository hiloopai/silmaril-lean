module

public import Silmaril.SSA.RunEffectRules.Derivation.Defs
public import Silmaril.SSA.RunEffects.Structural.Thms

import Silmaril.Proofs.SSA.RunEffectRules.Invariance

/-! A sufficient test on the input of the partial read-only invariant rule.
Uses Neel Krishnaswami’s lockset condition on a restricted invariant. -/

public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

/-- The combined input has no token. The invariant and exit type may
both inspect locksets away from these inputs. -/
theorem tokenFree_inv (hw : NomSepAlg.W1 A W)
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P F' F : CAssn T Γ} {δ : Fx}
    (free : TokenFree ((P.and F').star F)) (h : Reserved.Reg .part L r P δ)
    (ro : δ.ro) (φ : Fx) :
    Reserved.Reg .part (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) :=
  Proofs.tokenFree_inv hw free h ro φ

end SSA.RunEffects.Judgment
