module

public import Silmaril.SSA.Krishnaswami.Conc.TermSim.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaTerm.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaAssn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/TermSim.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- An instance of an assertion depends on the substitution only through its meaning. -/
theorem AssnD16.substS_congr {Γ Δ : Ctx S} (P : AssnD16 I Γ) {σ σ' : Subst Γ Δ}
    (h : I.substEnv σ = I.substEnv σ') : P.substS σ = P.substS σ' := by
  unfold AssnD16.substS
  congr 1

/-- An instance of a formula depends on the substitution only through its meaning. -/
theorem FmlInD16.subst_congr {T : ThrModelD16 I} {Γ Δ : Ctx S} (Q : FmlInD16 T Γ) {σ σ' : Subst Γ Δ}
    (h : I.substEnv σ = I.substEnv σ') : Q.subst σ = Q.subst σ' := by
  unfold FmlInD16.subst
  congr 1

/-- Two substitutions with the same meaning have lifts with the same meaning. -/
theorem ModelD16.substEnv_lift_congr {Γ Δ : Ctx S} {A : S.Ty} {σ σ' : Subst Γ Δ}
    (h : I.substEnv σ = I.substEnv σ') :
    I.substEnv (σ.lift (A := A)) = I.substEnv (σ'.lift (A := A)) := by
  funext δ
  obtain ⟨δ, a⟩ := δ
  rw [I.substEnv_lift, I.substEnv_lift, h]

variable {T : ThrModelD16 I}

/-- `r ∼ r'`: the same term, but for values that are equal in every environment. -/
inductive CTmD16.Sim : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTmD16 T Γ l P → CTmD16 T Γ l P → Prop
  | stoup {Γ : Ctx S} {l : S.LTy}  :
      Sim ((.stoup) : CTmD16 T Γ l (.lab l)) .stoup
  | fst {Γ : Ctx S} {l M₁ M₂ : S.LTy} {t t' : CTmD16 T Γ l (.lab (.prod M₁ M₂))} :
      Sim t t' → Sim (.fst t) (.fst t')
  | snd {Γ : Ctx S} {l M₁ M₂ : S.LTy} {t t' : CTmD16 T Γ l (.lab (.prod M₁ M₂))} :
      Sim t t' → Sim (.snd t) (.snd t')
  | pair {Γ : Ctx S} {l M₁ M₂ : S.LTy} {t t' : CTmD16 T Γ l (.lab M₁)} {s s' : CTmD16 T Γ l (.lab M₂)} :
      Sim t t' → Sim s s' → Sim (.pair t s) (.pair t' s')
  | top {Γ : Ctx S} {l : S.LTy}  :
      Sim ((.top) : CTmD16 T Γ l (.lab .top)) .top
  | lam {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {r r' : CTmD16 T (A :: Γ) l .reg} :
      Sim r r' → Sim (.lam r) (.lam r')
  | fix {Γ : Ctx S} {l l' M : S.LTy} {s s' : CTmD16 T Γ l (.lab l')} {t t' : CTmD16 T Γ (.prod l' M) (.lab M)} :
      Sim s s' → Sim t t' → Sim (.fix s t) (.fix s' t')
  | app {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {t t' : CTmD16 T Γ l (.lab (.arr A))} {v v' : Tm S .pure Γ A} :
      Sim t t' → (∀ γ, I.val v γ = I.val v' γ) → Sim (.app t v) (.app t' v')
  | let_ {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {v v' : Tm S .pure Γ A} {r r' : CTmD16 T (A :: Γ) l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r r' → Sim (.let_ v r) (.let_ v' r')
  | op {Γ : Ctx S} {l : S.LTy} (f : S.EOp) {v v' : Tm S .pure Γ (S.esrc f)} {r r' : CTmD16 T (S.etrg f :: Γ) l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r r' → Sim (.op f v r) (.op f v' r')
  | letpair {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} {v v' : Tm S .pure Γ (.prod A B)} {r r' : CTmD16 T (B :: A :: Γ) l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r r' → Sim (.letpair v r) (.letpair v' r')
  | case {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)} {r₁ r₁' : CTmD16 T (A :: Γ) l .reg} {r₂ r₂' : CTmD16 T (B :: Γ) l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r₁ r₁' → Sim r₂ r₂' → Sim (.case v r₁ r₂) (.case v' r₁' r₂')
  | abort {Γ : Ctx S} {l : S.LTy} {v v' : Tm S .pure Γ .zero} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim ((.abort v) : CTmD16 T Γ l .reg) (.abort v')
  | slet {Γ : Ctx S} {l M : S.LTy} {P : S.CTy} {t t' : CTmD16 T Γ l (.lab M)} {u u' : CTmD16 T Γ M P} :
      Sim t t' → Sim u u' → Sim (.slet t u) (.slet t' u')
  | observe {Γ : Ctx S} {l : S.LTy} (A : S.Ty) {Q Q' : AssnD16 I (A :: Γ)} {r r' : CTmD16 T (A :: Γ) l .reg} :
      Q = Q' → Sim r r' → Sim (.observe A Q r) (.observe A Q' r')
  | fork {Γ : Ctx S} {l : S.LTy} {P P' : FmlInD16 T Γ} {Q Q' : FmlInD16 T Γ} {c c' : CTmD16 T Γ (.arr .unit) .reg} {r r' : CTmD16 T (.base T.tid :: Γ) l .reg} :
      P = P' → Q = Q' → Sim c c' → Sim r r' → Sim (.fork P Q c r) (.fork P' Q' c' r')
  | join {Γ : Ctx S} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.tid)} {r r' : CTmD16 T Γ l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r r' → Sim (.join v r) (.join v' r')
  | detach {Γ : Ctx S} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.tid)} {r r' : CTmD16 T Γ l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r r' → Sim (.detach v r) (.detach v' r')
  | newlock {Γ : Ctx S} {l : S.LTy} {R R' : FmlInD16 T Γ} {r r' : CTmD16 T (.base T.lck :: Γ) l .reg} :
      R = R' → Sim r r' → Sim (.newlock R r) (.newlock R' r')
  | acquire {Γ : Ctx S} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.lck)} {r r' : CTmD16 T Γ l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r r' → Sim (.acquire v r) (.acquire v' r')
  | release {Γ : Ctx S} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.lck)} {r r' : CTmD16 T Γ l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r r' → Sim (.release v r) (.release v' r')
  | destroy {Γ : Ctx S} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.lck)} {r r' : CTmD16 T Γ l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r r' → Sim (.destroy v r) (.destroy v' r')

end Ref

end SSA
