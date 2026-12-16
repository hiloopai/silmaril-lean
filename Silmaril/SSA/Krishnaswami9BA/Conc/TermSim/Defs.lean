module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.TermSim.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaTerm.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/TermSim.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

/-- `r ∼ r'`: the same term, but for values that are equal in every environment. -/
inductive CTm9BA.Sim : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → CTm9BA T Γ ξ l P → CTm9BA T Γ
    ξ l P → Prop
  | stoup {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}  :
      Sim ((.stoup) : CTm9BA T Γ ξ l (.lab l)) .stoup
  | fst {Γ : Ctx S} {ξ : Comp Γ} {l M₁ M₂ : S.LTy} {t t' : CTm9BA T Γ ξ l (.lab (.prod M₁ M₂))} :
      Sim t t' → Sim (.fst t) (.fst t')
  | snd {Γ : Ctx S} {ξ : Comp Γ} {l M₁ M₂ : S.LTy} {t t' : CTm9BA T Γ ξ l (.lab (.prod M₁ M₂))} :
      Sim t t' → Sim (.snd t) (.snd t')
  | pair {Γ : Ctx S} {ξ : Comp Γ} {l M₁ M₂ : S.LTy} {t t' : CTm9BA T Γ ξ l (.lab M₁)}
      {s s' : CTm9BA T Γ ξ l (.lab M₂)} :
      Sim t t' → Sim s s' → Sim (.pair t s) (.pair t' s')
  | top {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}  :
      Sim ((.top) : CTm9BA T Γ ξ l (.lab .top)) .top
  | lam {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} {r r' : CTm9BA T (A :: Γ) ξ.c l .reg} :
      Sim r r' → Sim (.lam r) (.lam r')
  | fix {Γ : Ctx S} {ξ : Comp Γ} {l l' M : S.LTy} {s s' : CTm9BA T Γ ξ l (.lab l')}
      {t t' : CTm9BA T Γ ξ (.prod l' M) (.lab M)} :
      Sim s s' → Sim t t' → Sim (.fix s t) (.fix s' t')
  | app {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} {t t' : CTm9BA T Γ ξ l (.lab (.arr A))}
      {v v' : Tm S .pure ξ.ctx A} :
      Sim t t' → (∀ γ : I.env Γ, I.val v.lg γ = I.val v'.lg γ) → Sim (.app t v) (.app t' v')
  | let_ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} {v v' : Tm S .pure ξ.ctx A}
      {r r' : CTm9BA T (A :: Γ) ξ.c l .reg} :
      (∀ γ : I.env Γ, I.val v.lg γ = I.val v'.lg γ) → Sim r r' → Sim (.let_ v r) (.let_ v' r')
  | op {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (f : S.EOp) {v v' : Tm S .pure ξ.ctx (S.esrc f)}
      {r r' : CTm9BA T (S.etrg f :: Γ) ξ.c l .reg} :
      (∀ γ : I.env Γ, I.val v.lg γ = I.val v'.lg γ) → Sim r r' → Sim (.op f v r) (.op f v' r')
  | letpair {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty} {v v' : Tm S .pure ξ.ctx (.prod A B)}
      {r r' : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg} :
      (∀ γ : I.env Γ, I.val v.lg γ = I.val v'.lg γ) → Sim r r' → Sim (.letpair v r) (.letpair v' r')
  | case {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty} {v v' : Tm S .pure ξ.ctx (.sum A B)}
      {r₁ r₁' : CTm9BA T (A :: Γ) ξ.c l .reg} {r₂ r₂' : CTm9BA T (B :: Γ) ξ.c l .reg} :
      (∀ γ : I.env Γ, I.val v.lg γ = I.val v'.lg γ) → Sim r₁ r₁' → Sim r₂ r₂' → Sim (.case v r₁ r₂)
      (.case v' r₁' r₂')
  | abort {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {v v' : Tm S .pure ξ.ctx .zero} :
      (∀ γ : I.env Γ, I.val v.lg γ = I.val v'.lg γ) → Sim ((.abort v) : CTm9BA T Γ ξ l .reg)
      (.abort v')
  | slet {Γ : Ctx S} {ξ : Comp Γ} {l M : S.LTy} {P : S.CTy} {t t' : CTm9BA T Γ ξ l (.lab M)}
      {u u' : CTm9BA T Γ ξ M P} :
      Sim t t' → Sim u u' → Sim (.slet t u) (.slet t' u')
  | observe {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (A : S.Ty) {Q Q' : AssnD16 I (A :: Γ)}
      {r r' : CTm9BA T (A :: Γ) ξ.g l .reg} :
      Q = Q' → Sim r r' → Sim (.observe A Q r) (.observe A Q' r')
  | fork {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P P' : FmlInD16 T Γ} {Q Q' : FmlInD16 T Γ}
      {c c' : CTm9BA T Γ ξ (.arr .unit) .reg} {r r' : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} :
      P = P' → Q = Q' → Sim c c' → Sim r r' → Sim (.fork P Q c r) (.fork P' Q' c' r')
  | join {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {v v' : Tm S .pure ξ.ctx (.base T.tid)}
      {r r' : CTm9BA T Γ ξ l .reg} :
      (∀ γ : I.env Γ, I.val v.lg γ = I.val v'.lg γ) → Sim r r' → Sim (.join v r) (.join v' r')
  | detach {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {v v' : Tm S .pure ξ.ctx (.base T.tid)}
      {r r' : CTm9BA T Γ ξ l .reg} :
      (∀ γ : I.env Γ, I.val v.lg γ = I.val v'.lg γ) → Sim r r' → Sim (.detach v r) (.detach v' r')
  | newlock {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {R R' : FmlInD16 T Γ}
      {r r' : CTm9BA T (.base T.lck :: Γ) ξ.c l .reg} :
      R = R' → Sim r r' → Sim (.newlock R r) (.newlock R' r')
  | acquire {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {v v' : Tm S .pure ξ.ctx (.base T.lck)}
      {r r' : CTm9BA T Γ ξ l .reg} :
      (∀ γ : I.env Γ, I.val v.lg γ = I.val v'.lg γ) → Sim r r' → Sim (.acquire v r) (.acquire v' r')
  | release {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {v v' : Tm S .pure ξ.ctx (.base T.lck)}
      {r r' : CTm9BA T Γ ξ l .reg} :
      (∀ γ : I.env Γ, I.val v.lg γ = I.val v'.lg γ) → Sim r r' → Sim (.release v r) (.release v' r')
  | destroy {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {v v' : Tm S .pure ξ.ctx (.base T.lck)}
      {r r' : CTm9BA T Γ ξ l .reg} :
      (∀ γ : I.env Γ, I.val v.lg γ = I.val v'.lg γ) → Sim r r' → Sim (.destroy v r) (.destroy v' r')

end Ref

end SSA
