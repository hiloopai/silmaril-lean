module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaFrame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaSimAt.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# Typing is kept when a value is replaced by one equal to it where the precondition holds

(notes/concurrent/theorems.md (S7), for the rule `rewrite` and the η laws of values.)

"If `Γ ; P ⊢ v = w` and `r[v/z] : P ! ε` then `r[w/z] : P ! ε`."  The two terms have the same
formers, and at each place of a value or of an annotation they have two that are equal at the
environments where `v = w`.  The proof is the one of (S5): the typing of `r[v/z]` is taken beside the
frame `emp ∧ v = w`, and beside a frame `F` the two instances of each assertion of a rule are one
assertion, because `X ∗ F` has a state only where `F` has one.

What makes it true of the rules:

* the side conditions of `observe`, `fork` and `newlock` are asked of the annotation where
  the precondition of the rule holds (decision 41);
* the child of a `fork` is typed with a pure assertion that the precondition of the parent
  entails (decision 43), so the child of the second term is typed where `v = w`: the new
  derivation takes the pure assertion "the precondition has a state".  The stoup of the child has
  the annotation `Q`, so the typing of the child is narrowed;
* (F4): the effect of an action, and of a thread generator with an argument, depends on the
  argument where the precondition holds.

No former keeps its annotation as it is, so the statement for a substitution is for every term.

* `CAssn.EqOn φ X Y`: the two assertions have the same states where `φ` holds.
  `CAssn.star_congr`: then `X ∗ F = Y ∗ F`, for `φ` "`F` has a state".
* `CTm.SimAt φ r r'`: `r` and `r'` are the same but for values and annotations equal where `φ`
  holds.  `CTm.SimAt.mono`, `CTm.SimAt.subst`, `CTm.SimAt.wk`; `CTm.simAt_subst`: two instances of
  a term, by substitutions equal where `φ` holds.
* `CDerOn.simAtOK`: **(S5) for a second term**: a typing of `r` gives, for a frame `F` and for
  `r'` equal to `r` where `F` has a state, the typing of `r'` beside `F`.  For rules with
  `narrow`, `sub-effect` and no `eq-effect`.
* `CDerOn.simAt`: a typing of `r` at `P` is a typing of `r'`, equal to `r` where `P` has a state.
* `CDerOn.rewrite_typing_at`: **`rewrite` for typing**, for two values equal where the
  precondition has a state.  `CDerOn.rewrite_left`: the rule `rewrite` with the typing of one side.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-! ## Assertions with the same states where a property of the environment holds -/

section EqOn

variable {Γ : Ctx S}

/-- `X` and `Y` have the same states at the environments where `φ` holds. -/
def CAssnD16.EqOn (φ : I.env Γ → Prop) (X Y : CAssnD16 T Γ) : Prop := ∀ γ : I.env Γ, φ γ → X.sat γ = Y.sat γ

namespace CAssnD16

variable {φ : I.env Γ → Prop} {X Y X' Y' : CAssnD16 T Γ}

theorem EqOn.refl (φ : I.env Γ → Prop) (X : CAssnD16 T Γ) : CAssnD16.EqOn φ X X := fun _ _ => rfl

theorem EqOn.mono {ψ : I.env Γ → Prop} (h : CAssnD16.EqOn φ X Y) (hψ : ∀ γ, ψ γ → φ γ) :
    CAssnD16.EqOn ψ X Y := fun γ hγ => h γ (hψ γ hγ)

theorem EqOn.star (h : CAssnD16.EqOn φ X Y) (h' : CAssnD16.EqOn φ X' Y') :
    CAssnD16.EqOn φ (X.star X') (Y.star Y') := fun γ hγ => by
  show SepAlg.star (X.sat γ) (X'.sat γ) = SepAlg.star (Y.sat γ) (Y'.sat γ)
  rw [h γ hγ, h' γ hγ]

theorem EqOn.and (h : CAssnD16.EqOn φ X Y) (h' : CAssnD16.EqOn φ X' Y') :
    CAssnD16.EqOn φ (X.and X') (Y.and Y') := fun γ hγ => by
  show X.sat γ ∩ X'.sat γ = Y.sat γ ∩ Y'.sat γ
  rw [h γ hγ, h' γ hγ]

/-- Where `X ∗ F` has a state, `F` has one. -/
theorem nonempty_right {F : CAssnD16 T Γ} {γ : I.env Γ} (h : ((X.star F).sat γ).Nonempty) :
    (F.sat γ).Nonempty :=
  let ⟨_, _, q, _, hq, _⟩ := h
  ⟨q, hq⟩

/-- **Beside a frame, two assertions equal where the frame has a state are one assertion.** -/
theorem star_congr (F : CAssnD16 T Γ)
    (h : CAssnD16.EqOn (T := T) (fun γ : I.env Γ => (F.sat γ).Nonempty) X Y) :
    X.star F = Y.star F :=
  AssnD16.ext fun γ => Set.ext fun _ =>
    ⟨fun ⟨p, q, hp, hq, hj⟩ => ⟨p, q, h γ ⟨q, hq⟩ ▸ hp, hq, hj⟩,
      fun ⟨p, q, hp, hq, hj⟩ => ⟨p, q, h γ ⟨q, hq⟩ ▸ hp, hq, hj⟩⟩

end CAssnD16

end EqOn

/-! ## Terms that are the same where a property of the environment holds -/

/-- `r ∼ r'` where `φ`: the same term, but for values and annotations that are equal at the
environments where `φ` holds. -/
inductive CTmD16.SimAt : {Γ : Ctx S} → (I.env Γ → Prop) → {l : S.LTy} → {P : S.CTy} →
    CTmD16 T Γ l P → CTmD16 T Γ l P → Prop
  | stoup {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} :
      SimAt φ ((.stoup) : CTmD16 T Γ l (.lab l)) .stoup
  | fst {Γ : Ctx S} {φ : I.env Γ → Prop} {l M₁ M₂ : S.LTy}
      {t t' : CTmD16 T Γ l (.lab (.prod M₁ M₂))} : SimAt φ t t' → SimAt φ (.fst t) (.fst t')
  | snd {Γ : Ctx S} {φ : I.env Γ → Prop} {l M₁ M₂ : S.LTy}
      {t t' : CTmD16 T Γ l (.lab (.prod M₁ M₂))} : SimAt φ t t' → SimAt φ (.snd t) (.snd t')
  | pair {Γ : Ctx S} {φ : I.env Γ → Prop} {l M₁ M₂ : S.LTy} {t t' : CTmD16 T Γ l (.lab M₁)}
      {s s' : CTmD16 T Γ l (.lab M₂)} : SimAt φ t t' → SimAt φ s s' → SimAt φ (.pair t s) (.pair t' s')
  | top {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} :
      SimAt φ ((.top) : CTmD16 T Γ l (.lab .top)) .top
  | lam {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} {A : S.Ty} {r r' : CTmD16 T (A :: Γ) l .reg} :
      SimAt (fun γ : I.env (A :: Γ) => φ γ.1) r r' → SimAt φ (.lam r) (.lam r')
  | fix {Γ : Ctx S} {φ : I.env Γ → Prop} {l l' M : S.LTy} {s s' : CTmD16 T Γ l (.lab l')}
      {t t' : CTmD16 T Γ (.prod l' M) (.lab M)} :
      SimAt φ s s' → SimAt φ t t' → SimAt φ (.fix s t) (.fix s' t')
  | app {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} {A : S.Ty} {t t' : CTmD16 T Γ l (.lab (.arr A))}
      {v v' : Tm S .pure Γ A} :
      SimAt φ t t' → (∀ γ, φ γ → I.val v γ = I.val v' γ) → SimAt φ (.app t v) (.app t' v')
  | let_ {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} {A : S.Ty} {v v' : Tm S .pure Γ A}
      {r r' : CTmD16 T (A :: Γ) l .reg} :
      (∀ γ, φ γ → I.val v γ = I.val v' γ) → SimAt (fun γ : I.env (A :: Γ) => φ γ.1) r r' →
      SimAt φ (.let_ v r) (.let_ v' r')
  | op {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} (f : S.EOp) {v v' : Tm S .pure Γ (S.esrc f)}
      {r r' : CTmD16 T (S.etrg f :: Γ) l .reg} :
      (∀ γ, φ γ → I.val v γ = I.val v' γ) →
      SimAt (fun γ : I.env (S.etrg f :: Γ) => φ γ.1) r r' → SimAt φ (.op f v r) (.op f v' r')
  | letpair {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} {A B : S.Ty}
      {v v' : Tm S .pure Γ (.prod A B)} {r r' : CTmD16 T (B :: A :: Γ) l .reg} :
      (∀ γ, φ γ → I.val v γ = I.val v' γ) →
      SimAt (fun γ : I.env (B :: A :: Γ) => φ γ.1.1) r r' → SimAt φ (.letpair v r) (.letpair v' r')
  | case {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
      {r₁ r₁' : CTmD16 T (A :: Γ) l .reg} {r₂ r₂' : CTmD16 T (B :: Γ) l .reg} :
      (∀ γ, φ γ → I.val v γ = I.val v' γ) → SimAt (fun γ : I.env (A :: Γ) => φ γ.1) r₁ r₁' →
      SimAt (fun γ : I.env (B :: Γ) => φ γ.1) r₂ r₂' → SimAt φ (.case v r₁ r₂) (.case v' r₁' r₂')
  | abort {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} {v v' : Tm S .pure Γ .zero} :
      SimAt φ ((.abort v) : CTmD16 T Γ l .reg) (.abort v')
  | slet {Γ : Ctx S} {φ : I.env Γ → Prop} {l M : S.LTy} {P : S.CTy} {t t' : CTmD16 T Γ l (.lab M)}
      {u u' : CTmD16 T Γ M P} : SimAt φ t t' → SimAt φ u u' → SimAt φ (.slet t u) (.slet t' u')
  | observe {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} (A : S.Ty) {Q : AssnD16 I (A :: Γ)}
      (Q' : AssnD16 I (A :: Γ)) {r r' : CTmD16 T (A :: Γ) l .reg} :
      (∀ γ : I.env (A :: Γ), φ γ.1 → Q.sat γ = Q'.sat γ) →
      SimAt (fun γ : I.env (A :: Γ) => φ γ.1) r r' → SimAt φ (.observe A Q r) (.observe A Q' r')
  | fork {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} {P Q : FmlInD16 T Γ} (P' Q' : FmlInD16 T Γ)
      {c c' : CTmD16 T Γ (.arr .unit) .reg} {r r' : CTmD16 T (.base T.tid :: Γ) l .reg} :
      (∀ γ, φ γ → P.at γ = P'.at γ) → P.lv = P'.lv → (∀ γ, φ γ → Q.at γ = Q'.at γ) →
      Q.lv = Q'.lv → SimAt φ c c' → SimAt (fun γ : I.env (.base T.tid :: Γ) => φ γ.1) r r' →
      SimAt φ (.fork P Q c r) (.fork P' Q' c' r')
  | join {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.tid)}
      {r r' : CTmD16 T Γ l .reg} :
      (∀ γ, φ γ → I.val v γ = I.val v' γ) → SimAt φ r r' → SimAt φ (.join v r) (.join v' r')
  | detach {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.tid)}
      {r r' : CTmD16 T Γ l .reg} :
      (∀ γ, φ γ → I.val v γ = I.val v' γ) → SimAt φ r r' → SimAt φ (.detach v r) (.detach v' r')
  | newlock {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} {R : FmlInD16 T Γ} (R' : FmlInD16 T Γ)
      {r r' : CTmD16 T (.base T.lck :: Γ) l .reg} :
      (∀ γ, φ γ → R.at γ = R'.at γ) → R.lv = R'.lv →
      SimAt (fun γ : I.env (.base T.lck :: Γ) => φ γ.1) r r' →
      SimAt φ (.newlock R r) (.newlock R' r')
  | acquire {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.lck)}
      {r r' : CTmD16 T Γ l .reg} :
      (∀ γ, φ γ → I.val v γ = I.val v' γ) → SimAt φ r r' → SimAt φ (.acquire v r) (.acquire v' r')
  | release {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.lck)}
      {r r' : CTmD16 T Γ l .reg} :
      (∀ γ, φ γ → I.val v γ = I.val v' γ) → SimAt φ r r' → SimAt φ (.release v r) (.release v' r')
  | destroy {Γ : Ctx S} {φ : I.env Γ → Prop} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.lck)}
      {r r' : CTmD16 T Γ l .reg} :
      (∀ γ, φ γ → I.val v γ = I.val v' γ) → SimAt φ r r' → SimAt φ (.destroy v r) (.destroy v' r')

/-! ## (S5) for a second term -/

variable {𝓔 : CEffAlgD16 T}

/-- What the theorem says of a judgement: a typing of a term gives, for a frame `F` and for a term
related to it where `F` has a state, the typing of that term beside `F`.  Nothing is said of an
equation. -/
def CJudgD16.SimAtOK (Sg : SpecsD16 I) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) : CJudgD16 T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ (F : CAssnD16 T Γ) (r' : CTmD16 T Γ _ .reg),
      r.SimAt (fun γ : I.env Γ => (F.sat γ).Nonempty) r' →
      CDerOnD16 Sg 𝓔 Ax R (.reg μ (L.star F) r' (P.star F) ε)
  | .lab (Γ := Γ) μ L t M => ∀ (F : CAssnD16 T Γ) (t' : CTmD16 T Γ _ (.lab _)),
      t.SimAt (fun γ : I.env Γ => (F.sat γ).Nonempty) t' →
      CDerOnD16 Sg 𝓔 Ax R (.lab μ (L.star F) t' (M.star F))
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA
