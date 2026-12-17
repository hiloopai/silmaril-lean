module

public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderGen.Thms

import Silmaril.Proofs.SSA.RunEffectRules.Acquire

/-! Neel Krishnaswami, *ssa-v2*, invariant safety §7.12(4) at
`26b65f27bbb41acd9277548fd81c824699bcaaa2`. Silmaril proof
adapting the frame split in `RunEffects.Reg.acquire`, itself
based on his `scRuns_acquire`. -/

public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {F : CAssn T Γ}
  {R : FmlIn T Γ} {v : Tm S .pure ξ.ctx (.base T.lck)} {m : WithTop ℕ} {O : Finset ℕ}

/-- A whole unheld lock propagates the nonblocking tag.
The continuation need only meet the effect clause. -/
theorem acquire1 (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) {δ : Fx}
    (cont : CEffRegR L r ((((Designated.Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldA 1 one_pos (le_refl 1) v.lg R)).star F) δ) :
    CEffRegR L (.acquire v r) (((Designated.Ref.obsA T Γ m O).star
      (lockA 1 one_pos (le_refl 1) v.lg R)).star F) (Fx.nbOnly.both δ) :=
  Proofs.acquire1 he hi hw hl cont

end SSA.RunEffects.Judgment
