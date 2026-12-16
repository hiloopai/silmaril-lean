module

public import Silmaril.SSA.ResetSimulation.Defs

public section

namespace SSA.ResetSimulation.Proofs

open Nom SepAlg Ref BaseStructure Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {𝓔 : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {m : Mode} {P Q : Assn I (A :: Γ)}

variable {u : RTm I Γ l (.lab (.arr A))}

theorem assoc {j n : S.LTy} {B : S.CTy} (r : RTm I Γ l B)
    (v : RTm I Γ j (.lab l)) (w : RTm I Γ n (.lab j)) :
    (r.ssubst v).ssubst w = r.ssubst (v.ssubst w) := by
  induction r generalizing j n <;> simp_all [RTm.ssubst, ssubst_wk]

theorem id_subst {B : S.CTy} (r : RTm I Γ l B) : r.subst (Subst.id Γ) = r := by
  induction r <;> simp_all [RTm.subst, Subst.lift_id, Assn.substS_id, Tm.subst_id]

private theorem eta_body (r : RTm I (A :: Γ) l .reg) :
    (r.ren (Ren.wk (A := A)).lift).subst₁ (.var .z) = r := by
  rw [RTm.subst₁, ← subst_ofRen, subst_subst, ← Subst.lift_ofRen, Subst.lift_comp_cons, Subst.comp_id]
  have h : (Subst.ofRen (Ren.wk (Γ := Γ) (A := A))).cons (.var .z) = Subst.id (A :: Γ) := by
    funext B x
    cases x <;> rfl
  rw [h, id_subst]

theorem swap {R T : Assn I Γ} : (R.star T).Entails (T.star R) :=
  fun _ _ ⟨p,q,hp,hq,j⟩ => ⟨q,p,hq,hp,join_comm j⟩

theorem jump {φ : Fx} {ε : 𝓔.E (A :: Γ)}
    (ht : Der Sg 𝓔 (.lab m (L.wk (A := A)) u.wk (LTyR.arr A P φ).wk))
    (h : φ.le (𝓔.fx ε)) :
    Der Sg 𝓔 (.reg m (L.wk (A := A)) (.app u.wk (.var .z)) P ε) :=
  (Der.app ht (.var .z) h).conseq
    (by intro ⟨γ,x⟩ w k; simpa only [Assn.subst, Assn.map, Model.val, Model.var] using k)

theorem coarse : Fx.none.le (𝓔.fx (Γ := Γ) 𝓔.inhale) :=
  ⟨𝓔.not_inhale _, 𝓔.not_inhale _, 𝓔.not_inhale _⟩

variable (g : EffectSubst 𝓔) (hq : Silmaril.SSA.FixIgnores.Precise Q)

include g hq in
theorem takeStep {r : RTm I (A :: Γ) l .reg} {ε : 𝓔.E (A :: Γ)}
    (h : Der Sg 𝓔 (.reg m L.wk r P ε)) :
    Der Sg 𝓔 (.reg m L.wk (.exhale .unit Q.wk r.wk) (P.star Q) (𝓔.seq 𝓔.exhale ε)) := by
  have z := weaken_nameFree g h .unit Std.supp_punit
  exact (Der.exhale (F := P) .unit hq (Der.conseq z (fun _ _ e => e.1))).conseq swap

include g in
theorem putStep {r : RTm I (A :: Γ) l .reg} {ε : 𝓔.E (A :: Γ)}
    (h : Der Sg 𝓔 (.reg .part L.wk r (P.star Q) ε)) :
    Der Sg 𝓔 (.reg .part L.wk (.inhale .unit Q.wk r.wk) P (𝓔.seq 𝓔.inhale ε)) :=
  .inhale (weaken_nameFree g (h.conseq swap) .unit Std.supp_punit)

include g hq in
theorem simulator :
    Der Sg 𝓔 (.lab .tot ((rest P).set Fx.one) (remove Q .stoup)
      ((inv P Q).set (𝓔.fx (Γ := A :: Γ) (𝓔.seq 𝓔.exhale 𝓔.one)))) :=
  Der.lam (takeStep g hq (jump (u := .stoup) Der.stoup (Fx.one_le _)))

variable (hA : ∀ x : I.ty A, supp (𝔸 := 𝔸) x = ∅)

include g hq hA in
theorem remove_typed (h : Der Sg 𝓔 (.lab .part L u (rest P))) :
    Der Sg 𝓔 (.lab .part L (remove Q u) (inv P Q)) :=
  (Der.lam (takeStep g hq (jump (weaken_nameFree g h A hA) coarse))).subLab
    (.arr (fun _ _ h => h) (Fx.le_none _))

include g hA in
theorem refill_typed (h : Der Sg 𝓔 (.lab .part L u (inv P Q))) :
    Der Sg 𝓔 (.lab .part L (refill Q u) (rest P)) :=
  (Der.lam (putStep g (jump (weaken_nameFree g h A hA) coarse))).subLab
    (.arr (fun _ _ h => h) (Fx.le_none _))

include g hA in
theorem app_beta {r : RTm I (A :: Γ) l .reg} {ε : 𝓔.E (A :: Γ)}
    (h : Der Sg 𝓔 (.lab .part L (.lam r) (rest P))) (hr : Der Sg 𝓔 (.reg .part L.wk r P ε)) :
    Der Sg 𝓔 (.eqReg L.wk (.app (RTm.lam r).wk (.var .z)) r P) := by
  rw [← eta_body r] at hr
  have e := Der.arrBeta (r := r.ren Ren.wk.lift) (jump (weaken_nameFree g h A hA) coarse) hr
  rw [eta_body] at e
  exact e

theorem put_wk (Q : Assn I Γ) (r : RTm I Γ l .reg) :
    (RTm.inhale .unit Q.wk r.wk).wk (A := .unit) = .inhale .unit Q.wk.wk r.wk.wk := by
  rw [wk_eq_subst, RTm.subst, subst_wk, ← wk_eq_subst]
  congr 1
  apply Assn.ext
  rintro ⟨⟨γ, x⟩, y⟩
  change Q.sat (I.substEnv (Subst.wk (A := .unit)).lift ((γ,x),y)).1 = Q.sat γ
  rw [Model.substEnv_lift, Model.substEnv_wk]

include g hq hA in
theorem factor (hu : Der Sg 𝓔 (.lab .part L u (inv P Q))) :
    Der Sg 𝓔 (.eqLab L (remove Q (refill Q u)) (hv Q u) (inv P Q)) := by
  have r := putStep g (jump (weaken_nameFree g hu A hA) coarse)
  have e := app_beta g hA (refill_typed g hA hu) r
  have z := weaken_nameFree g e .unit Std.supp_punit
  have v := Der.congExhale (F := P) .unit hq (Der.conseqEq z (fun _ _ t => t.1))
  rw [put_wk] at v
  exact Der.congLam (v.conseqEq swap)

end SSA.ResetSimulation.Proofs
