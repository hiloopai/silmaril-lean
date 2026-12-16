module

public import Silmaril.SSA.HigherEEC.Symbols
public import Silmaril.SSA.Krishnaswami.EEC.DualSem.Thms

public section

namespace Silmaril.Proofs.SSA.HigherEEC.Expansion

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open _root_.SSA (Sig Model Distributive ElgotModel HEqV)
open _root_.SSA.EEC (Interp Ctx Stoup Var Val Cmp VTy CTy RTy LTy ofTy)
open _root_.SSA.Model (Copow HEqC)
open Silmaril.SSA.HigherEEC Silmaril.SSA.HigherEEC.Expansion
open Silmaril.SSA.StrongIndexed.Closed (unc unc_comp)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  [MonoidalClosed V] {S : Sig} {N : ElgotModel V} (I : Interp S N)

private theorem vObj (A : VTy S.Base) : vt I (ofValue A) = I.vt A := valObj_ofValue _ _ _
private theorem cObj (P : CTy S.Base) : ct I (ofComputation P) = I.ct P := compObj_ofComputation _ _ _

private theorem retObj (p : RTy S.Base) : ct I (retPorts p).returns = I.ct p.toC :=
  (congrArg (ct I) (returns_eq p)).trans (cObj I _)

private theorem labObj (p : LTy S.Base) : ct I (labPorts p).labels = I.ct p.toC :=
  (congrArg (ct I) (labels_eq p)).trans (cObj I _)

private theorem retPay : (p : RTy S.Base) → vt I (retPorts p).payload = I.vt p.car
  | .ret a => vObj I a
  | .oplus p q => congrArg₂ Distributive.sum (retPay p) (retPay q)
  | .empty => rfl

private theorem labPay : (p : LTy S.Base) → vt I (labPorts p).payload = I.vt p.car
  | .arr a => vObj I a
  | .with_ p q => congrArg₂ Distributive.sum (labPay p) (labPay q)
  | .top => rfl

private theorem retData : (p : RTy S.Base) →
    HEq (Ports.ret (ground N I.base) (retPorts p)) (I.ret p)
  | .ret a => Copow.free_heq _ _ (vObj I a)
  | .oplus p q =>
    Copow.sum_heq (retPay I p) (retPay I q) (retObj I p) (retObj I q) (retData p) (retData q)
  | .empty => HEq.rfl

private theorem labData : (p : LTy S.Base) →
    HEq (Ports.lab (ground N I.base) (labPorts p)) (I.lab p)
  | .arr a => Copow.free_heq N.toModel.dual _ (vObj I a)
  | .with_ p q =>
    Copow.sum_heq (M := N.toModel.dual) (labPay I p) (labPay I q) (labObj I p) (labObj I q)
      (labData p) (labData q)
  | .top => HEq.rfl

private theorem iterAt_agrees {X : Value S.Base} {P Q : Computation S.Base} {Γ : V}
    (p q : RTy S.Base) (hp : (retPorts p).returns = P) (hq : (retPorts q).returns = Q)
    {t : Code S X (.hom P (.sum Q P))}
    {u : Γ ⟶ N.hom (I.ct p.toC) (N.coprod (I.ct q.toC) (I.ct p.toC))}
    (h : N.toModel.HEqC (run I t) u) :
    N.toModel.HEqC (run I (iterAt (retPorts p) (retPorts q) hp hq t)) (I.it p q u) := by
  subst P Q
  exact HEqC.it N.itD (retPay I p) (retPay I q) (retObj I q) (retData I p) (retData I q) h

private theorem fixAt_agrees {X : Value S.Base} {P Q : Computation S.Base} {Γ : V}
    (p q : LTy S.Base) (hp : (labPorts p).labels = P) (hq : (labPorts q).labels = Q)
    {t : Code S X (.hom (.prod P Q) Q)}
    {u : Γ ⟶ N.hom (N.prod (I.ct p.toC) (I.ct q.toC)) (I.ct q.toC)}
    (h : N.toModel.HEqC (run I t) u) :
    N.toModel.HEqC (run I (fixAt (labPorts p) (labPorts q) hp hq t)) (I.fx p q u) := by
  subst P Q
  exact HEqC.ofDual (HEqC.it (M := N.toModel.dual) N.itL
    (labPay I q) (labPay I p) (labObj I p) (labData I q) (labData I p) h.dual)

private theorem lookup_agrees : {Γ : Ctx S} → {A : VTy S.Base} → (x : Var Γ A) →
    HEqV (run I (lookup x)) (I.var x)
  | _ :: Γ, A, .z => HEqV.snd (context_eq I Γ) (vObj I A)
  | A :: Γ, _, .s i => (HEqV.fst (context_eq I Γ) (vObj I A)).comp (lookup_agrees i)

omit [Distributive V] in
private theorem apply_arrow {Γ A B : V} (f : A ⟶ B) (a : Γ ⟶ A) :
    lift (𝟙 Γ) a ≫ unc Γ A B (toUnit Γ ≫ (unc _ A B).symm ((λ_ A).hom ≫ f)) = a ≫ f := by
  rw [unc_comp, Equiv.apply_symm_apply, leftUnitor_hom, whiskerRight_snd_assoc, lift_snd_assoc]

private theorem call_agrees {X : Value S.Base} {Γ : V} {A B : VTy S.Base}
    (c : Symbol S (.fn (ofValue A) (ofValue B))) (f : I.vt A ⟶ I.vt B)
    (hc : symbols I c = arrow N I.base A B f) {v : Code S X (ofValue A)} {a : Γ ⟶ I.vt A}
    (ha : HEqV (run I v) a) : HEqV (run I (.app (.const c) v)) (a ≫ f) := by
  change HEqV (lift (𝟙 _) (run I v) ≫ unc _ _ _ (toUnit _ ≫ symbols I c)) _
  rw [hc]
  let g := move (vObj I A) (vObj I B) f
  change HEqV (lift (𝟙 _) (run I v) ≫ unc _ _ _ (toUnit _ ≫ (unc _ _ _).symm ((λ_ _).hom ≫ g))) _
  rw [apply_arrow]
  exact ha.comp ⟨vObj I A, vObj I B, cast_heq _ _⟩

-- The two judgments are mutually recursive. Retain the object equations at
-- each step so that the source congruences apply also to nested binders.
mutual
theorem value_agrees : {Γ : Ctx S} → {A : VTy S.Base} → (v : Val S Γ A) →
    HEqV (run I (expandV v)) (I.interpV v)
  | _, _, .var i => lookup_agrees I i
  | Γ, _, .unit => HEqV.toUnit (context_eq I Γ)
  | _, _, .pair a b => (value_agrees a).lift (value_agrees b)
  | _, _, .pop f a => call_agrees I (.pure f) (I.pop f) rfl (value_agrees a)
  | _, _, .inl a => (value_agrees a).comp (HEqV.inl (vObj I _) (vObj I _))
  | _, _, .inr b => (value_agrees b).comp (HEqV.inr (vObj I _) (vObj I _))
  | _, _, .llam t => (compute_agrees t).toV
  | Γ, _, .let_ a b =>
    ((HEqV.id (context_eq I Γ)).lift (value_agrees a)).comp (value_agrees b)
  | Γ, _, .letpair a b =>
    ((HEqV.id (context_eq I Γ)).lift (value_agrees a)).comp
      ((HEqV.unpair (context_eq I Γ) (vObj I _) (vObj I _)).comp (value_agrees b))
  | Γ, _, .case a b c =>
    ((HEqV.id (context_eq I Γ)).lift (value_agrees a)).comp
      (HEqV.case (context_eq I Γ) (vObj I _) (vObj I _) (value_agrees b) (value_agrees c))
  | Γ, A, .abort a =>
    ((HEqV.id (context_eq I Γ)).lift (value_agrees a)).comp (HEqV.abort (context_eq I Γ) (vObj I A))

theorem compute_agrees : {Γ : Ctx S} → {Δ : Stoup S} → {P : CTy S.Base} → (t : Cmp S Γ Δ P) →
    N.toModel.HEqC (run I (expandC t)) (I.interpC t)
  | Γ, _, _, .let_ a t =>
    HEqC.precomp ((HEqV.id (context_eq I Γ)).lift (value_agrees a)) (compute_agrees t)
  | Γ, _, _, .letpair a t =>
    HEqC.precomp ((HEqV.id (context_eq I Γ)).lift (value_agrees a))
      (HEqC.precomp (HEqV.unpair (context_eq I Γ) (vObj I _) (vObj I _)) (compute_agrees t))
  | Γ, _, _, .case a t u =>
    HEqC.precomp ((HEqV.id (context_eq I Γ)).lift (value_agrees a))
      (HEqC.case (context_eq I Γ) (vObj I _) (vObj I _) (compute_agrees t) (compute_agrees u))
  | Γ, Δ, P, .abort a =>
    HEqC.precomp ((HEqV.id (context_eq I Γ)).lift (value_agrees a))
      (HEqC.abort (context_eq I Γ) (stoup_eq I Δ) (cObj I P))
  | Γ, _, P, .stoup => HEqC.id (context_eq I Γ) (cObj I P)
  | _, _, _, .lapp a t =>
    (compute_agrees t).comp (HEqC.ofV (value_agrees a) (cObj I _) (cObj I _))
  | _, _, _, .slet t u => (compute_agrees t).comp (compute_agrees u)
  | Γ, _, _, .star => HEqC.id (context_eq I Γ) rfl
  | _, _, _, .letstar t u => (compute_agrees t).comp (compute_agrees u)
  | _, _, _, .tens a t =>
    (compute_agrees t).comp (HEqC.precomp (value_agrees a) (HEqC.inn (vObj I _) (cObj I _)))
  | Γ, _, _, .lettens t u =>
    (compute_agrees t).comp (HEqC.cocur (context_eq I Γ) (vObj I _) (compute_agrees u))
  | Γ, _, _, .lam t => HEqC.cur (context_eq I Γ) (vObj I _) (compute_agrees t)
  | _, _, _, .app t a =>
    (compute_agrees t).comp (HEqC.precomp (value_agrees a) (HEqC.ev (vObj I _) (cObj I _)))
  | _, _, _, .pair t u => (compute_agrees t).pair (compute_agrees u)
  | Γ, _, _, .fst t => (compute_agrees t).comp (HEqC.pfst (context_eq I Γ) (cObj I _) (cObj I _))
  | Γ, _, _, .snd t => (compute_agrees t).comp (HEqC.psnd (context_eq I Γ) (cObj I _) (cObj I _))
  | Γ, Δ, _, .top => HEqC.bang (context_eq I Γ) (stoup_eq I Δ)
  | Γ, _, _, .inl t => (compute_agrees t).comp (HEqC.cinl (context_eq I Γ) (cObj I _) (cObj I _))
  | Γ, _, _, .inr t => (compute_agrees t).comp (HEqC.cinr (context_eq I Γ) (cObj I _) (cObj I _))
  | _, _, _, .match_ t u v => (compute_agrees t).comp ((compute_agrees u).copair (compute_agrees v))
  | Γ, _, P, .absurd t => (compute_agrees t).comp (HEqC.init (context_eq I Γ) (cObj I P))
  | _, _, _, .opd f a =>
    HEqC.ofV (call_agrees I (B := .U (.F (ofTy (S.etrg f)))) (.direct f) (I.eopD f) rfl
      (value_agrees a)) rfl (cObj I (.F (ofTy (S.etrg f))))
  | _, _, _, .opl f a t =>
    (compute_agrees t).comp (HEqC.ofV (call_agrees I (B := .lolli (.arr (ofTy (S.etrg f)) .ans) .ans)
      (.label f) (I.eopL f) rfl (value_agrees a)) (cObj I (.arr (ofTy (S.etrg f)) .ans)) rfl)
  | _, _, _, .iter (S₁ := p) (S₂ := q) s t =>
    (compute_agrees s).comp (iterAt_agrees I p q (returns_eq p) (returns_eq q) (compute_agrees t))
  | _, _, _, .fix (L := p) (M := q) s t =>
    (compute_agrees s).comp (fixAt_agrees I p q (labels_eq p) (labels_eq q) (compute_agrees t))
end

end Silmaril.Proofs.SSA.HigherEEC.Expansion
