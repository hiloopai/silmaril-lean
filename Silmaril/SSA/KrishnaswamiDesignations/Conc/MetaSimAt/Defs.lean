module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaSimAt.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaFrame.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaRewrite.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSimAt.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

/-! ## Assertions with the same states where a property of the environment holds -/

section EqOn

variable {Γ : Ctx S} {ξ : Comp Γ}

/-- `X` and `Y` have the same states at the environments where `φ` holds. -/
def CAssn.EqOn (φ : I.env Γ → Prop) (X Y : CAssn T Γ) : Prop := ∀ γ : I.env Γ, φ γ → X.sat γ = Y.sat γ

namespace CAssn

variable {φ : I.env Γ → Prop} {X Y X' Y' : CAssn T Γ}

theorem EqOn.refl (φ : I.env Γ → Prop) (X : CAssn T Γ) : CAssn.EqOn φ X X := fun _ _ => rfl

theorem EqOn.mono {ψ : I.env Γ → Prop} (h : CAssn.EqOn φ X Y) (hψ : ∀ γ, ψ γ → φ γ) :
    CAssn.EqOn ψ X Y := fun γ hγ => h γ (hψ γ hγ)

theorem EqOn.star (h : CAssn.EqOn φ X Y) (h' : CAssn.EqOn φ X' Y') :
    CAssn.EqOn φ (X.star X') (Y.star Y') := fun γ hγ => by
  show SepAlg.star (X.sat γ) (X'.sat γ) = SepAlg.star (Y.sat γ) (Y'.sat γ)
  rw [h γ hγ, h' γ hγ]

theorem EqOn.and (h : CAssn.EqOn φ X Y) (h' : CAssn.EqOn φ X' Y') :
    CAssn.EqOn φ (X.and X') (Y.and Y') := fun γ hγ => by
  show X.sat γ ∩ X'.sat γ = Y.sat γ ∩ Y'.sat γ
  rw [h γ hγ, h' γ hγ]

/-- Where `X ∗ F` has a state, `F` has one. -/
theorem nonempty_right {F : CAssn T Γ} {γ : I.env Γ} (h : ((X.star F).sat γ).Nonempty) :
    (F.sat γ).Nonempty :=
  let ⟨_, _, q, _, hq, _⟩ := h
  ⟨q, hq⟩

/-- **Beside a frame, two assertions equal where the frame has a state are one assertion.** -/
theorem star_congr (F : CAssn T Γ)
    (h : CAssn.EqOn (T := T) (fun γ : I.env Γ => (F.sat γ).Nonempty) X Y) :
    X.star F = Y.star F :=
  Assn.ext fun γ => Set.ext fun _ =>
    ⟨fun ⟨p, q, hp, hq, hj⟩ => ⟨p, q, h γ ⟨q, hq⟩ ▸ hp, hq, hj⟩,
      fun ⟨p, q, hp, hq, hj⟩ => ⟨p, q, h γ ⟨q, hq⟩ ▸ hp, hq, hj⟩⟩

end CAssn

end EqOn

/-! ## Terms that are the same where a property of the environment holds -/

/-- `r ∼ r'` where `φ`: the same term, but for values and annotations that are equal at the
environments where `φ` holds.  The two terms may have two markings of the context: a value is
compared as a logical term. -/
inductive CTm.SimAt : {Γ : Ctx S} → {ξ ξ' : Comp Γ} → (I.env Γ → Prop) → {l : S.LTy} →
    {P : S.CTy} → CTm T Γ ξ l P → CTm T Γ ξ' l P → Prop
  | stoup {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} :
      SimAt φ ((.stoup) : CTm T Γ ξ l (.lab l)) ((.stoup) : CTm T Γ ξ' l (.lab l))
  | fst {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l M₁ M₂ : S.LTy}
      {t : CTm T Γ ξ l (.lab (.prod M₁ M₂))} {t' : CTm T Γ ξ' l (.lab (.prod M₁ M₂))} : SimAt φ t
      t' → SimAt φ (.fst t) (.fst t')
  | snd {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l M₁ M₂ : S.LTy}
      {t : CTm T Γ ξ l (.lab (.prod M₁ M₂))} {t' : CTm T Γ ξ' l (.lab (.prod M₁ M₂))} : SimAt φ t
      t' → SimAt φ (.snd t) (.snd t')
  | pair {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l M₁ M₂ : S.LTy}
      {t : CTm T Γ ξ l (.lab M₁)} {t' : CTm T Γ ξ' l (.lab M₁)}
      {s : CTm T Γ ξ l (.lab M₂)} {s' : CTm T Γ ξ' l (.lab M₂)} : SimAt φ t t' → SimAt φ s s' →
      SimAt φ (.pair t s) (.pair t' s')
  | top {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} :
      SimAt φ ((.top) : CTm T Γ ξ l (.lab .top)) ((.top) : CTm T Γ ξ' l (.lab .top))
  | lam {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {A : S.Ty}
      {r : CTm T (A :: Γ) ξ.c l .reg} {r' : CTm T (A :: Γ) ξ'.c l .reg} :
      SimAt (fun γ : I.env (A :: Γ) => φ γ.1) r r' → SimAt φ (.lam r) (.lam r')
  | fix {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l l' M : S.LTy}
      {s : CTm T Γ ξ l (.lab l')} {s' : CTm T Γ ξ' l (.lab l')}
      {t : CTm T Γ ξ (.prod l' M) (.lab M)} {t' : CTm T Γ ξ' (.prod l' M) (.lab M)} :
      SimAt φ s s' → SimAt φ t t' → SimAt φ (.fix s t) (.fix s' t')
  | app {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {A : S.Ty}
      {t : CTm T Γ ξ l (.lab (.arr A))} {t' : CTm T Γ ξ' l (.lab (.arr A))}
      {v : Tm S .pure ξ.ctx A} {v' : Tm S .pure ξ'.ctx A} :
      SimAt φ t t' → (∀ γ, φ γ → I.val v.lg γ = I.val v'.lg γ) → SimAt φ (.app t v) (.app t' v')
  | let_ {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {A : S.Ty}
      {v : Tm S .pure ξ.ctx A} {v' : Tm S .pure ξ'.ctx A}
      {r : CTm T (A :: Γ) ξ.c l .reg} {r' : CTm T (A :: Γ) ξ'.c l .reg} :
      (∀ γ, φ γ → I.val v.lg γ = I.val v'.lg γ) → SimAt (fun γ : I.env (A :: Γ) => φ γ.1) r r' →
      SimAt φ (.let_ v r) (.let_ v' r')
  | op {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} (f : S.EOp)
      {v : Tm S .pure ξ.ctx (S.esrc f)} {v' : Tm S .pure ξ'.ctx (S.esrc f)}
      {r : CTm T (S.etrg f :: Γ) ξ.c l .reg} {r' : CTm T (S.etrg f :: Γ) ξ'.c l .reg} :
      (∀ γ, φ γ → I.val v.lg γ = I.val v'.lg γ) →
      SimAt (fun γ : I.env (S.etrg f :: Γ) => φ γ.1) r r' → SimAt φ (.op f v r) (.op f v' r')
  | letpair {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {A B : S.Ty}
      {v : Tm S .pure ξ.ctx (.prod A B)} {v' : Tm S .pure ξ'.ctx (.prod A B)}
      {r : CTm T (B :: A :: Γ) ξ.c.c l .reg} {r' : CTm T (B :: A :: Γ) ξ'.c.c l .reg} :
      (∀ γ, φ γ → I.val v.lg γ = I.val v'.lg γ) →
      SimAt (fun γ : I.env (B :: A :: Γ) => φ γ.1.1) r r' → SimAt φ (.letpair v r) (.letpair v' r')
  | case {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {A B : S.Ty}
      {v : Tm S .pure ξ.ctx (.sum A B)} {v' : Tm S .pure ξ'.ctx (.sum A B)}
      {r₁ : CTm T (A :: Γ) ξ.c l .reg} {r₁' : CTm T (A :: Γ) ξ'.c l .reg}
      {r₂ : CTm T (B :: Γ) ξ.c l .reg} {r₂' : CTm T (B :: Γ) ξ'.c l .reg} :
      (∀ γ, φ γ → I.val v.lg γ = I.val v'.lg γ) → SimAt (fun γ : I.env (A :: Γ) => φ γ.1) r₁ r₁' →
      SimAt (fun γ : I.env (B :: Γ) => φ γ.1) r₂ r₂' → SimAt φ (.case v r₁ r₂) (.case v' r₁' r₂')
  | abort {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {v : Tm S .pure ξ.ctx .zero}
      {v' : Tm S .pure ξ'.ctx .zero} :
      SimAt φ ((.abort v) : CTm T Γ ξ l .reg) (.abort v')
  | slet {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l M : S.LTy} {P : S.CTy}
      {t : CTm T Γ ξ l (.lab M)} {t' : CTm T Γ ξ' l (.lab M)}
      {u : CTm T Γ ξ M P} {u' : CTm T Γ ξ' M P} : SimAt φ t t' → SimAt φ u u' → SimAt φ (.slet t u)
      (.slet t' u')
  | observe {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} (A : S.Ty)
      {Q : Assn I (A :: Γ)}
      (Q' : Assn I (A :: Γ)) {r : CTm T (A :: Γ) ξ.g l .reg} {r' : CTm T (A :: Γ) ξ'.g l .reg} :
      (∀ γ : I.env (A :: Γ), φ γ.1 → Q.sat γ = Q'.sat γ) →
      SimAt (fun γ : I.env (A :: Γ) => φ γ.1) r r' → SimAt φ (.observe A Q r) (.observe A Q' r')
  | fork {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {P Q : FmlIn T Γ}
      (P' Q' : FmlIn T Γ)
      {c : CTm T Γ ξ (.arr .unit) .reg} {c' : CTm T Γ ξ' (.arr .unit) .reg}
      {r : CTm T (.base T.tid :: Γ) ξ.c l .reg} {r' : CTm T (.base T.tid :: Γ) ξ'.c l .reg} :
      (∀ γ, φ γ → P.at γ = P'.at γ) → P.lv = P'.lv → (∀ γ, φ γ → Q.at γ = Q'.at γ) →
      Q.lv = Q'.lv → SimAt φ c c' → SimAt (fun γ : I.env (.base T.tid :: Γ) => φ γ.1) r r' →
      SimAt φ (.fork P Q c r) (.fork P' Q' c' r')
  | join {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy}
      {v : Tm S .pure ξ.ctx (.base T.tid)} {v' : Tm S .pure ξ'.ctx (.base T.tid)}
      {r : CTm T Γ ξ l .reg} {r' : CTm T Γ ξ' l .reg} :
      (∀ γ, φ γ → I.val v.lg γ = I.val v'.lg γ) → SimAt φ r r' → SimAt φ (.join v r) (.join v' r')
  | detach {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy}
      {v : Tm S .pure ξ.ctx (.base T.tid)} {v' : Tm S .pure ξ'.ctx (.base T.tid)}
      {r : CTm T Γ ξ l .reg} {r' : CTm T Γ ξ' l .reg} :
      (∀ γ, φ γ → I.val v.lg γ = I.val v'.lg γ) → SimAt φ r r' → SimAt φ (.detach v r)
      (.detach v' r')
  | newlock {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy} {R : FmlIn T Γ}
      (R' : FmlIn T Γ)
      {r : CTm T (.base T.lck :: Γ) ξ.c l .reg} {r' : CTm T (.base T.lck :: Γ) ξ'.c l .reg} :
      (∀ γ, φ γ → R.at γ = R'.at γ) → R.lv = R'.lv →
      SimAt (fun γ : I.env (.base T.lck :: Γ) => φ γ.1) r r' →
      SimAt φ (.newlock R r) (.newlock R' r')
  | acquire {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy}
      {v : Tm S .pure ξ.ctx (.base T.lck)} {v' : Tm S .pure ξ'.ctx (.base T.lck)}
      {r : CTm T Γ ξ l .reg} {r' : CTm T Γ ξ' l .reg} :
      (∀ γ, φ γ → I.val v.lg γ = I.val v'.lg γ) → SimAt φ r r' → SimAt φ (.acquire v r)
      (.acquire v' r')
  | release {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy}
      {v : Tm S .pure ξ.ctx (.base T.lck)} {v' : Tm S .pure ξ'.ctx (.base T.lck)}
      {r : CTm T Γ ξ l .reg} {r' : CTm T Γ ξ' l .reg} :
      (∀ γ, φ γ → I.val v.lg γ = I.val v'.lg γ) → SimAt φ r r' → SimAt φ (.release v r)
      (.release v' r')
  | destroy {Γ : Ctx S} {ξ ξ' : Comp Γ} {φ : I.env Γ → Prop} {l : S.LTy}
      {v : Tm S .pure ξ.ctx (.base T.lck)} {v' : Tm S .pure ξ'.ctx (.base T.lck)}
      {r : CTm T Γ ξ l .reg} {r' : CTm T Γ ξ' l .reg} :
      (∀ γ, φ γ → I.val v.lg γ = I.val v'.lg γ) → SimAt φ r r' → SimAt φ (.destroy v r)
      (.destroy v' r')

/-! ## (S5) for a second term -/

variable {𝓔 : CEffAlg T}

/-- What the theorem says of a judgement: a typing of a term gives, for a frame `F` and for a term
related to it where `F` has a state, the typing of that term beside `F`.  Nothing is said of an
equation. -/
def CJudg.SimAtOK (Sg : Specs I) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) : CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ (F : CAssn T Γ) (ξ' : Comp Γ) (r' : CTm T Γ ξ' _ .reg),
      r.SimAt (fun γ : I.env Γ => (F.sat γ).Nonempty) r' →
      CDerOn Sg 𝓔 Ax R (.reg μ (L.star F) r' (P.star F) ε)
  | .lab (Γ := Γ) μ L t M => ∀ (F : CAssn T Γ) (ξ' : Comp Γ) (t' : CTm T Γ ξ' _ (.lab _)),
      t.SimAt (fun γ : I.env Γ => (F.sat γ).Nonempty) t' →
      CDerOn Sg 𝓔 Ax R (.lab μ (L.star F) t' (M.star F))
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA.Designated
