module

public import Silmaril.SSA.ContextsComparison.Calculus.Defs
public import Silmaril.SSA.ContextsComparison.UpTo.Thms
import Silmaril.SSA.Krishnaswami.Conc.MetaLaw.Thms
import Silmaril.SSA.Krishnaswami.Conc.LawAgree.Thms
import Silmaril.Proofs.SSA.ContextsComparison.Calculus.Labels

/-! # Idempotence and weakening for argument-dependent havoc -/

public section

namespace SSA.ContextsComparison.Calculus.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {b : Bool}
  {A : S.Ty} {t u : CTm T Γ l (.lab (.arr A))} {P : CAssn T (A :: Γ)}
  {Q Q' : Assn I (A :: Γ)} {φ : Fx}

local notation "D" => CDer Sg 𝓔 Ax

/-- The label transformer also works as a stoup substitution. -/
theorem hv_ssubst {k : S.LTy} (z : CTm T Γ k (.lab l)) :
    (hv Q t).ssubst z = hv Q (t.ssubst z) := by
  simp only [hv, CTm.havoc, CTm.ssubst, ← CTm.ssubst_wk]

/-- Havoc distributes over a pure case split as an identity of trees.
Both branches weaken the footprint. -/
theorem havoc_case {B : S.Ty} (R : Assn I Γ) (v : Tm S .pure Γ (.sum A B))
    (r : CTm T (A :: Γ) l .reg) (s : CTm T (B :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.havoc R (.case v r s)).den γ =
      (CTm.case v (CTm.havoc R.wk r) (CTm.havoc R.wk s)).den γ := by
  rw [den_havoc]
  cases e : I.val v γ <;> simp only [CTm.den, e, den_havoc] <;> rfl

private theorem eta_body (r : CTm T (A :: Γ) l .reg) :
    (r.ren (Ren.wk (A := A)).lift).subst₁ (.var .z) = r := by
  rw [CTm.subst₁, ← CTm.subst_ofRen, CTm.subst_subst, ← Subst.lift_ofRen,
    Subst.lift_comp_cons, Subst.comp_id]
  have h : (Subst.ofRen (Ren.wk (Γ := Γ) (A := A))).cons (.var .z) = Subst.id (A :: Γ) := by
    funext B x
    cases x <;> rfl
  rw [h, ConcurrentSyntax.subst_id]

variable (cl : CLaw.SubstClosed 𝓔 Ax)
include cl

/-- A partial label stays partially typed. This statement makes no
read-only or progress claim about the added havoc. -/
theorem hv_typed (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.lab .part L t (.arr A ((liftA T Q).star P) φ))) :
    D (.lab .part L (hv Q t) (.arr A ((liftA T Q).star P) Fx.none)) := by
  exact .subLab .part (.lam .part (UpTo.typing cl hd (jump cl h))) (.set_none _)

/-- Equal continuations under a restored footprint remain equal
when the footprint is reset on entry. -/
theorem hv_cong (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (e : D (.eqLab b L t u (.arr A ((liftA T Q).star P) φ))) :
    D (.eqLab b L (hv Q t) (hv Q u) (.arr A ((liftA T Q).star P) φ)) := by
  exact .congLam φ (UpTo.congruence cl hd (apply_eq cl e))

private theorem at_argument (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.lab .part L t (.arr A ((liftA T Q).star P) φ))) :
    D (.eqReg b L.wk (.app (hv Q t).wk (.var .z)) (CTm.havoc Q (.app t.wk (.var .z)))
      ((liftA T Q).star P)) := by
  let r := CTm.havoc Q (.app t.wk (.var .z))
  have hr := UpTo.typing cl hd (jump cl h)
  change D (.reg .part _ r _ _) at hr
  change D (.eqReg b _ _ r _)
  rw [← eta_body r]
  exact .arrBeta (jump cl (hv_typed cl hd h)) ((eta_body r).symm ▸ hr)

/-- The label form of havoc idempotence in §4.9. -/
theorem hv_idem (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.lab .part L t (.arr A ((liftA T Q).star P) φ))) :
    D (.eqLab b L (hv Q (hv Q t)) (hv Q t) (.arr A ((liftA T Q).star P) φ)) := by
  exact .congLam φ (.transReg (UpTo.congruence cl hd (at_argument cl hd h))
    (UpTo.idem cl hd (jump cl h)))

/-- A stronger footprint also determines the split. The receiver
that ignores the larger family still ignores its restriction. -/
theorem ignores_weaken (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) (ent : Q'.Entails Q)
    (h : D (.lab .part L t (.arr A ((liftA T Q).star P) φ)))
    (e : D (.eqLab b L t (hv Q t) (.arr A ((liftA T Q).star P) φ))) :
    D (.eqLab b L t (hv Q' t) (.arr A ((liftA T Q').star P) φ)) := by
  have hd' : ∀ γ, ((Q'.wk (A := .unit)).fam γ).Determinate :=
    fun γ _ _ _ _ _ _ _ hj hk hx hy => hd γ hj hk (ent γ hx) (ent γ hy)
  have h' : D (.lab .part L t (.arr A ((liftA T Q').star P) φ)) := by
    refine .subLab .part h (.arr ?_ (Fx.le_refl _))
    rintro γ _ ⟨x, y, ⟨hx, ht, ho⟩, hy, hj⟩
    exact ⟨x, y, ⟨ent γ hx, ht, ho⟩, hy, hj⟩
  have eq := UpTo.ignores_weaken cl hd ent (jump cl h) (.transReg (apply_eq cl e) (at_argument cl hd h))
  exact extensional cl h' (hv_typed cl hd' h') (.transReg eq (.symmReg (at_argument cl hd' h')))

/-- Calling the transformed label havocs exactly the footprint
instantiated by the actual argument. -/
theorem hv_app (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.lab .part L t (.arr A ((liftA T Q).star P) φ))) (v : Tm S .pure Γ A) :
    D (.eqReg b L (.app (hv Q t) v) (CTm.havoc (Q.subst v) (.app t v))
      (((liftA T Q).star P).subst v)) := by
  let σ := (Subst.id Γ).cons v
  have e := (at_argument (b := b) cl hd h).subst cl σ
  change D (.eqReg b (L.wk.substS σ) ((CTm.app (hv Q t).wk (.var .z)).subst σ)
    ((CTm.havoc Q (.app t.wk (.var .z))).subst σ) (((liftA T Q).star P).substS σ)) at e
  have app (s : CTm T Γ l (.lab (.arr A))) : (CTm.app s.wk (.var .z)).subst σ = .app s v := by
    simp only [CTm.subst, Tm.subst, Subst.cons, Tm.up_pure, σ, CTm.wk_eq_subst, CTm.subst_subst,
      Subst.wk_comp_cons, ConcurrentSyntax.subst_id]
  have pred (R : Assn I (A :: Γ)) : R.substS σ = R.subst v :=
    Assn.ext fun γ => by simp only [σ, Assn.substS, Assn.subst, Assn.map, Model.substEnv_cons, Model.substEnv_id]
  have pre (R : CAssn T (A :: Γ)) : R.substS σ = R.subst v :=
    Assn.ext fun γ => by simp only [σ, Assn.substS, Assn.subst, Assn.map, Model.substEnv_cons, Model.substEnv_id]
  rwa [CTm.subst_havoc, app, app, pred, pre, LTyR.substS_wk_cons, LTyR.substS_id] at e

/-- Applying a label that ignores a footprint absorbs its instantiated havoc. -/
theorem ignores_app (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.lab .part L t (.arr A ((liftA T Q).star P) φ)))
    (e : D (.eqLab b L t (hv Q t) (.arr A ((liftA T Q).star P) φ))) (v : Tm S .pure Γ A) :
    D (.eqReg b L (.app t v) (CTm.havoc (Q.subst v) (.app t v)) (((liftA T Q).star P).subst v)) := by
  exact .transReg (.congApp e v) (hv_app cl hd h v)

end SSA.ContextsComparison.Calculus.Proofs
