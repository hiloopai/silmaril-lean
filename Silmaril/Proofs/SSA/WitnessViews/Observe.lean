module

public import Silmaril.SSA.BasePreservation.Escape.Defs
public import Silmaril.SSA.WitnessViews.Defs

/-! # Typing observation at a restricted exit

Independent extension of **Neel Krishnaswami**’s *ssa-v2* base label equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/witness-views.md`.
-/

@[expose] public noncomputable section

namespace SSA.WitnessViews.Proofs

open Ref Nom SSA.Std SepAlg HeapTypicality RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Z B : sig.Ty}
open SSA.BasePreservation.Escape (Proven)

def skip (R : Assn (model N) (A :: Γ)) (B : sig.Ty) : Assn (model N) (A :: B :: Γ) :=
  R.map (fun δ => (δ.1.1, δ.2)) (fun _ _ => rfl)

def liftView (R : Assn (model N) (A :: Z :: Γ)) (B : sig.Ty) :
    Assn (model N) (A :: Z :: B :: Γ) :=
  R.map (fun δ => ((δ.1.1.1, δ.1.2), δ.2)) (fun _ _ => rfl)

abbrev arr (Q : Assn (model N) (A :: Γ)) := LTyR.arr A Q Fx.none

theorem look_wk (R : Assn (model N) (A :: Γ)) : (look R).wk (A := B) = look (skip R B) := by
  have e : R.ren (Ren.wk (A := B)).lift = skip R B := by
    apply Assn.ext
    rintro ⟨⟨γ, b⟩, a⟩
    change R.sat ((model N).renEnv Ren.wk.lift ((γ, b), a)) = R.sat (γ, a)
    rw [Model.renEnv_lift, Model.renEnv_wk]
  exact congrArg look e

theorem view_wk (R : Assn (model N) (A :: Z :: Γ)) :
    (view R).wk (A := B) = view (liftView R B) := by
  have e : R.ren (Ren.wk (A := B)).lift.lift = liftView R B := by
    apply Assn.ext
    rintro ⟨⟨⟨γ, b⟩, z⟩, a⟩
    change R.sat ((model N).renEnv Ren.wk.lift.lift (((γ, b), z), a)) = R.sat ((γ, z), a)
    rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk]
  exact congrArg view e

theorem look_at {Q T : Assn (model N) (A :: Γ)} (f : Reads Q)
    (v : Tm sig .pure Γ A) {P : Assn (model N) Γ}
    (hq : P.Entails (Q.subst v)) (ht : P.Entails (T.subst v)) :
    Proven (.reg .part (arr T) (look Q) P Fx.none) ∧
      Proven (.eqReg (arr T) (look Q) (.app .stoup v) P) := by
  let K := LTyR.arr (I := model N) A (Assn.eqTop v) .one
  let r : RTm (model N) (A :: Γ) (.arr A) .reg := .app .stoup (.var .z)
  have body : Proven (.reg .part K.wk r (((Q.subst v).star .emp).wk.and (Assn.eqTop v)) Fx.one) := by
    refine .conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_
    rintro ⟨γ, a⟩ w ⟨_, eq⟩
    change (model N).val (.var .z) (γ, a) = (model N).val v γ
    rw [Model.val_var]
    exact eq
  have rd : Proven (.reg .part K (look Q) P (Fx.one.both .one)) :=
    .conseq (.observe v f body) (fun γ w h => ⟨w, emp, hq γ h, rfl, join_emp w⟩)
  have c := Der.roInv rd ⟨trivial, trivial⟩ P .emp Fx.none
  have b : ((Assn.eqTop v).and P.wk |>.star Assn.emp.wk).Entails T := by
    rintro ⟨γ, a⟩ w ⟨w', _, ⟨eq, hp⟩, rfl, j⟩
    have e := join_cancel j (join_emp w)
    subst w'
    change a = (model N).val v γ at eq
    subst a
    exact ht γ hp
  have read : Proven (.reg .part (arr T) (look Q) P Fx.none) :=
    .subEffectReg (.narrowReg (.conseq c (fun _ w h => ⟨w, emp, ⟨h, h⟩, rfl, join_emp w⟩))
      (.arr b ⟨And.right, And.right, And.right⟩)) (Fx.le_none _)
  have jump : Proven (.reg .part (arr T) (.app .stoup v) P Fx.none) :=
    .conseq (.app .stoup v (Fx.le_refl _)) ht
  have sub : r.subst₁ v = .app .stoup v := by
    change RTm.app .stoup (Tm.subst ((Subst.id Γ).cons v) (.var .z)) = _
    simp only [Tm.subst, Tm.up_pure]
    rfl
  have eq := Der.observeLaw v r f (fun γ w h => ⟨w, emp, hq γ h, trivial, join_emp w⟩)
    read (sub.symm ▸ jump)
  exact ⟨read, sub ▸ eq⟩

theorem look_reg {R T : Assn (model N) (A :: Γ)} (f : Reads R)
    {P : Assn (model N) Γ} (h : P.Entails (R.and T).ex) :
    Proven (.reg .part (arr T) (look R) P Fx.none) := by
  apply Der.conseq _ h
  apply Der.exReg
  rw [look_wk]
  have term (Q : Assn (model N) (A :: Γ)) : Q.Entails ((skip Q A).subst (.var .z)) := by
    rintro ⟨γ, x⟩ w hx
    change w ∈ Q.sat (γ, (model N).val (.var .z) (γ, x))
    rw [Model.val_var]
    exact hx
  exact (look_at (Q := skip R A) (T := skip T A) (P := R.and T) (fun δ => f δ.1) (.var .z)
    (fun δ _ p => term R δ p.1) (fun δ _ p => term T δ p.2)).1

theorem view_lab {R : Assn (model N) (A :: Z :: Γ)} (f : Reads R)
    {T : Assn (model N) (A :: Γ)} {P : Assn (model N) (Z :: Γ)}
    (h : P.Entails (R.and (skip T Z)).ex) :
    Proven (.lab .part (arr T) (view R) (arr P)) := by
  have d : Proven (.reg .part (arr T).wk (look R) P Fx.none) := look_reg f h
  exact Der.lam d

end SSA.WitnessViews.Proofs
