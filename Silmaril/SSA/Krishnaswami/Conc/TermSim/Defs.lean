module

public import Silmaril.SSA.Krishnaswami.Conc.MetaTerm.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaAssn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/TermSim.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Terms that are the same but for values equal in every environment

`r ∼ r'` (`CTm.Sim`): the two terms have the same formers and the same annotations, and at each
place of a value they have two values with the same meaning in every environment.  It is what two
instances `r[σ]` and `r[σ']` are when `σ` and `σ'` denote the same map of environments: the
annotations are semantic, so the two instances of an annotation are one.

* `Assn.substS_congr`, `FmlIn.subst_congr`: an instance of an annotation depends on the
  substitution only through its meaning.
* `CTm.Sim`, `CTm.Sim.refl`.
* `CTm.Sim.subst`: if `r ∼ r'` and `σ`, `σ'` denote the same map then `r[σ] ∼ r'[σ']`.
  `CTm.Sim.wk`; `CTm.Sim.subst₁`: `r[v/x] ∼ r[w/x]` when `v` and `w` are equal in every
  environment.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- An instance of an assertion depends on the substitution only through its meaning. -/
theorem Assn.substS_congr {Γ Δ : Ctx S} (P : Assn I Γ) {σ σ' : Subst Γ Δ}
    (h : I.substEnv σ = I.substEnv σ') : P.substS σ = P.substS σ' := by
  unfold Assn.substS
  congr 1

/-- An instance of a formula depends on the substitution only through its meaning. -/
theorem FmlIn.subst_congr {T : ThrModel I} {Γ Δ : Ctx S} (Q : FmlIn T Γ) {σ σ' : Subst Γ Δ}
    (h : I.substEnv σ = I.substEnv σ') : Q.subst σ = Q.subst σ' := by
  unfold FmlIn.subst
  congr 1

/-- Two substitutions with the same meaning have lifts with the same meaning. -/
theorem Model.substEnv_lift_congr {Γ Δ : Ctx S} {A : S.Ty} {σ σ' : Subst Γ Δ}
    (h : I.substEnv σ = I.substEnv σ') :
    I.substEnv (σ.lift (A := A)) = I.substEnv (σ'.lift (A := A)) := by
  funext δ
  obtain ⟨δ, a⟩ := δ
  rw [I.substEnv_lift, I.substEnv_lift, h]

variable {T : ThrModel I}

/-- `r ∼ r'`: the same term, but for values that are equal in every environment. -/
inductive CTm.Sim : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTm T Γ l P → CTm T Γ l P → Prop
  | stoup {Γ : Ctx S} {l : S.LTy}  :
      Sim ((.stoup) : CTm T Γ l (.lab l)) .stoup
  | fst {Γ : Ctx S} {l M₁ M₂ : S.LTy} {t t' : CTm T Γ l (.lab (.prod M₁ M₂))} :
      Sim t t' → Sim (.fst t) (.fst t')
  | snd {Γ : Ctx S} {l M₁ M₂ : S.LTy} {t t' : CTm T Γ l (.lab (.prod M₁ M₂))} :
      Sim t t' → Sim (.snd t) (.snd t')
  | pair {Γ : Ctx S} {l M₁ M₂ : S.LTy} {t t' : CTm T Γ l (.lab M₁)} {s s' : CTm T Γ l (.lab M₂)} :
      Sim t t' → Sim s s' → Sim (.pair t s) (.pair t' s')
  | top {Γ : Ctx S} {l : S.LTy}  :
      Sim ((.top) : CTm T Γ l (.lab .top)) .top
  | lam {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {r r' : CTm T (A :: Γ) l .reg} :
      Sim r r' → Sim (.lam r) (.lam r')
  | fix {Γ : Ctx S} {l l' M : S.LTy} {s s' : CTm T Γ l (.lab l')} {t t' : CTm T Γ (.prod l' M) (.lab M)} :
      Sim s s' → Sim t t' → Sim (.fix s t) (.fix s' t')
  | app {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {t t' : CTm T Γ l (.lab (.arr A))} {v v' : Tm S .pure Γ A} :
      Sim t t' → (∀ γ, I.val v γ = I.val v' γ) → Sim (.app t v) (.app t' v')
  | let_ {Γ : Ctx S} {l : S.LTy} {A : S.Ty} {v v' : Tm S .pure Γ A} {r r' : CTm T (A :: Γ) l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r r' → Sim (.let_ v r) (.let_ v' r')
  | op {Γ : Ctx S} {l : S.LTy} (f : S.EOp) {v v' : Tm S .pure Γ (S.esrc f)} {r r' : CTm T (S.etrg f :: Γ) l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r r' → Sim (.op f v r) (.op f v' r')
  | letpair {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} {v v' : Tm S .pure Γ (.prod A B)} {r r' : CTm T (B :: A :: Γ) l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r r' → Sim (.letpair v r) (.letpair v' r')
  | case {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)} {r₁ r₁' : CTm T (A :: Γ) l .reg} {r₂ r₂' : CTm T (B :: Γ) l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r₁ r₁' → Sim r₂ r₂' → Sim (.case v r₁ r₂) (.case v' r₁' r₂')
  | abort {Γ : Ctx S} {l : S.LTy} {v v' : Tm S .pure Γ .zero} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim ((.abort v) : CTm T Γ l .reg) (.abort v')
  | slet {Γ : Ctx S} {l M : S.LTy} {P : S.CTy} {t t' : CTm T Γ l (.lab M)} {u u' : CTm T Γ M P} :
      Sim t t' → Sim u u' → Sim (.slet t u) (.slet t' u')
  | inhale {Γ : Ctx S} {l : S.LTy} (A : S.Ty) {Q Q' : Assn I (A :: Γ)} {r r' : CTm T (A :: Γ) l .reg} :
      Q = Q' → Sim r r' → Sim (.inhale A Q r) (.inhale A Q' r')
  | exhale {Γ : Ctx S} {l : S.LTy} (A : S.Ty) {Q Q' : Assn I (A :: Γ)} {r r' : CTm T (A :: Γ) l .reg} :
      Q = Q' → Sim r r' → Sim (.exhale A Q r) (.exhale A Q' r')
  | observe {Γ : Ctx S} {l : S.LTy} (A : S.Ty) {Q Q' : Assn I (A :: Γ)} {r r' : CTm T (A :: Γ) l .reg} :
      Q = Q' → Sim r r' → Sim (.observe A Q r) (.observe A Q' r')
  | new {Γ : Ctx S} {l : S.LTy} {r r' : CTm T (.base I.loc :: Γ) l .reg} :
      Sim r r' → Sim (.new r) (.new r')
  | fork {Γ : Ctx S} {l : S.LTy} {P P' : FmlIn T Γ} {Q Q' : FmlIn T Γ} {c c' : CTm T Γ (.arr .unit) .reg} {r r' : CTm T (.base T.tid :: Γ) l .reg} :
      P = P' → Q = Q' → Sim c c' → Sim r r' → Sim (.fork P Q c r) (.fork P' Q' c' r')
  | join {Γ : Ctx S} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.tid)} {r r' : CTm T Γ l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r r' → Sim (.join v r) (.join v' r')
  | detach {Γ : Ctx S} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.tid)} {r r' : CTm T Γ l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r r' → Sim (.detach v r) (.detach v' r')
  | newlock {Γ : Ctx S} {l : S.LTy} {R R' : FmlIn T Γ} {r r' : CTm T (.base T.lck :: Γ) l .reg} :
      R = R' → Sim r r' → Sim (.newlock R r) (.newlock R' r')
  | acquire {Γ : Ctx S} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.lck)} {r r' : CTm T Γ l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r r' → Sim (.acquire v r) (.acquire v' r')
  | release {Γ : Ctx S} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.lck)} {r r' : CTm T Γ l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r r' → Sim (.release v r) (.release v' r')
  | destroy {Γ : Ctx S} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.lck)} {r r' : CTm T Γ l .reg} :
      (∀ γ, I.val v γ = I.val v' γ) → Sim r r' → Sim (.destroy v r) (.destroy v' r')

end Ref

end SSA
