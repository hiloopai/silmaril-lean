module

public import Silmaril.SSA.RunEffectRules.Generators.Thms
public import Silmaril.SSA.RunEffectRules.Nonblocking.Thms

import Silmaril.Proofs.SSA.RunEffectRules.Threads

/-! Continuations after enabled thread nodes, for Neel Krishnaswami's
§7.1 effects. The old segment hypothesis applies only to a prefix. -/

public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable {L : LTyR T.parts Γ l} {P F : CAssn T Γ} {δ : Fx}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl
variable (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
include h0

theorem newlock {R : FmlIn T Γ} {r : CTm T (.base T.lck :: Γ) ξ.c l .reg}
    (prec : ∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ))
    (cont : Reserved.CEffReg L.wk r ((lockA 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk) δ) :
    Reserved.CEffReg L (.newlock R r) (R.assn.star F) (Fx.nbOnly.both δ) :=
  Proofs.newlock he hi hw hl h0 prec cont

variable {r : CTm T Γ ξ l .reg} {v : Tm S .pure ξ.ctx (.base T.lck)} {R : FmlIn T Γ}

theorem detach {Q : FmlIn T Γ} {v : Tm S .pure ξ.ctx (.base T.tid)}
    (empty : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) (cont : Reserved.CEffReg L r F δ) :
    Reserved.CEffReg L (.detach v r) ((handle v.lg Q).star F) (Fx.nbOnly.both δ) :=
  Proofs.detach he hi hw hl h0 empty cont

theorem release {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hu : x ≤ 1}
    (cont : Reserved.CEffReg L r (((Designated.Ref.obsA T Γ m (O.erase R.lv)).star (lockA x hx hu v.lg R)).star F) δ) :
    Reserved.CEffReg L (.release v r)
      ((((Designated.Ref.obsA T Γ m O).star R.assn).star (heldA x hx hu v.lg R)).star F) (Fx.nbOnly.both δ) :=
  Proofs.release he hi hw hl h0 cont

theorem destroy (cont : Reserved.CEffReg L r (R.assn.star F) δ) :
    Reserved.CEffReg L (.destroy v r) ((lockA 1 one_pos (le_refl 1) v.lg R).star F)
      (Fx.nbOnly.both δ) :=
  Proofs.destroy he hi hw hl h0 cont

end SSA.RunEffects.Judgment
