module

public import Silmaril.SSA.DataImplementation.Rules.Defs

/-!
Specialize Neel Krishnaswami's location rules at a provably equal binder type.
Only the index is transported. The fresh-name operation is unchanged.
-/

public section

namespace SSA.Ref.DataImplementation.Proofs.Location

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {𝓔 : EffAlg I} {Γ : Ctx S} {l : S.LTy}
  {L : LTyR I Γ l} {N : S.Ty} (h : N = .base I.loc)

theorem new {m : Mode} {P : Assn I Γ} {r : RTm I (N :: Γ) l .reg} {ε : 𝓔.E Γ} :
    Der Sg 𝓔 (.reg m L.wk r (P.wk.and Assn.fresh) (𝓔.wk ε)) →
    Der Sg 𝓔 (.reg m L (newAt h r) P (𝓔.seq 𝓔.new ε)) := by
  subst N
  exact Der.new

theorem newInhaleTotal {A : S.Ty} {P : Assn I (A :: N :: Γ)} {F : Assn I Γ} {r : RTm I (A :: N :: Γ)
    l .reg} {ε : 𝓔.E Γ} :
    AvailAt h P →
    Der Sg 𝓔 (.reg .tot L.wk.wk r ((P.star F.wk.wk).and (Assn.fresh (Γ := Γ) (A := N)).wk)
    (𝓔.wk (𝓔.wk ε))) →
    Der Sg 𝓔 (.reg .tot L (newAt h (.inhale A P r)) F (𝓔.seq 𝓔.new (𝓔.seq 𝓔.inhale ε))) := by
  subst N
  exact Der.newInhaleTotal

theorem congNew {P : Assn I Γ} {r r' : RTm I (N :: Γ) l .reg} :
    Der Sg 𝓔 (.eqReg L.wk r r' (P.wk.and Assn.fresh)) →
    Der Sg 𝓔 (.eqReg L (newAt h r) (newAt h r') P) := by
  subst N
  exact Der.congNew

theorem newDiscard {ε ε' : 𝓔.E Γ} {P : Assn I Γ} (r : RTm I Γ l .reg) :
    Der Sg 𝓔 (.reg .part L (newAt h r.wk) P ε) →
    Der Sg 𝓔 (.reg .part L r P ε') →
    Der Sg 𝓔 (.eqReg L (newAt h r.wk) r (P)) := by
  subst N
  exact Der.newDiscard r

theorem newCommInhale {ε ε' : 𝓔.E Γ} {A : S.Ty} {P : Assn I (A :: Γ)} {R : Assn I Γ} {r : RTm I (A
    :: N :: Γ) l .reg} :
    Der Sg 𝓔 (.reg .part L (newAt h (.inhale A (P.ren Ren.wk.lift) r)) R ε) →
    Der Sg 𝓔 (.reg .part L (.inhale A P (newAt h (r.ren Ren.swap))) R ε') →
    Der Sg 𝓔 (.eqReg L (newAt h (.inhale A (P.ren Ren.wk.lift) r)) (.inhale A P (newAt h (r.ren
      Ren.swap))) (R)) := by
  subst N
  exact Der.newCommInhale

theorem newCommExhale {ε ε' : 𝓔.E Γ} {A : S.Ty} {P : Assn I (A :: Γ)} {R : Assn I Γ} {r : RTm I (A
    :: N :: Γ) l .reg} :
    Der Sg 𝓔 (.reg .part L (newAt h (.exhale A (P.ren Ren.wk.lift) r)) R ε) →
    Der Sg 𝓔 (.reg .part L (.exhale A P (newAt h (r.ren Ren.swap))) R ε') →
    Der Sg 𝓔 (.eqReg L (newAt h (.exhale A (P.ren Ren.wk.lift) r)) (.exhale A P (newAt h (r.ren
      Ren.swap))) (R)) := by
  subst N
  exact Der.newCommExhale

theorem newCommObserve {ε ε' : 𝓔.E Γ} {A : S.Ty} {P : Assn I (A :: Γ)} {R : Assn I Γ} {r : RTm I (A
    :: N :: Γ) l .reg} :
    Der Sg 𝓔 (.reg .part L (newAt h (.observe A (P.ren Ren.wk.lift) r)) R ε) →
    Der Sg 𝓔 (.reg .part L (.observe A P (newAt h (r.ren Ren.swap))) R ε') →
    Der Sg 𝓔 (.eqReg L (newAt h (.observe A (P.ren Ren.wk.lift) r)) (.observe A P (newAt h (r.ren
      Ren.swap))) (R)) := by
  subst N
  exact Der.newCommObserve

theorem newCommNew {ε ε' : 𝓔.E Γ} {R : Assn I Γ} {r : RTm I (N :: N :: Γ) l .reg} :
    Der Sg 𝓔 (.reg .part L (newAt h (newAt h r)) R ε) →
    Der Sg 𝓔 (.reg .part L (newAt h (newAt h (r.ren Ren.swap))) R ε') →
    Der Sg 𝓔 (.eqReg L (newAt h (newAt h r)) (newAt h (newAt h (r.ren Ren.swap))) (R)) := by
  subst N
  exact Der.newCommNew

theorem newInhaleExhale {ε ε' : 𝓔.E Γ} {A : S.Ty} {P : Assn I (A :: N :: Γ)} {F : Assn I Γ} (r : RTm
    I Γ l .reg) :
    AvailAt h P → (∀ δ : I.env (A :: N :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) →
    Der Sg 𝓔 (.reg .part L (newAt h (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) F ε) →
    Der Sg 𝓔 (.reg .part L r F ε') →
    Der Sg 𝓔 (.eqReg L (newAt h (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) r (F)) := by
  subst N
  exact Der.newInhaleExhale r

theorem newInhale {ε ε' : 𝓔.E Γ} {P : Assn I Γ} (r : RTm I (N :: Γ) l .reg) :
    Function.Surjective I.ofName →
    Der Sg 𝓔 (.reg .part L (newAt h r) P ε) →
    Der Sg 𝓔 (.reg .part L (.inhale N Assn.emp r) P ε') →
    Der Sg 𝓔 (.eqReg L (newAt h r) (.inhale N Assn.emp r) (P)) := by
  subst N
  exact Der.newInhale r

theorem replace {A : S.Ty} {P F : Assn I Γ} {Q : Assn I (A :: N :: Γ)} {c : RTm I Γ (.arr A) .reg}
    {ε₀ ε ε' : 𝓔.E Γ} (r : RTm I (A :: Γ) l .reg) :
    Der Sg 𝓔 (.reg .tot (.arr A (Assn.ex ((Q.ren Ren.swap).and Assn.fresh₂)) Fx.one) c P ε₀) →
      𝓔.pred .nb ε₀ →
    (∀ γ, (P.sat γ).Subsingleton) → NoChoice Q → Function.Surjective I.ofName →
    Der Sg 𝓔 (.reg .part L (.slet (.lam r) c) (P.star F) ε) →
    Der Sg 𝓔 (.reg .part L (.exhale .unit P.wk (newAt h (.inhale A (Q.ren Ren.wk.lift.lift) ((r.ren
      Ren.wk.lift).ren Ren.wk.lift)))) (P.star F) ε') →
    Der Sg 𝓔 (.eqReg L (.slet (.lam r) c) (.exhale .unit P.wk (newAt h (.inhale A (Q.ren
      Ren.wk.lift.lift) ((r.ren Ren.wk.lift).ren Ren.wk.lift)))) (P.star F)) := by
  subst N
  exact Der.replace r

end SSA.Ref.DataImplementation.Proofs.Location
