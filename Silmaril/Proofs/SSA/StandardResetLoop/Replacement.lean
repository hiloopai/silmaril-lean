module

public import Silmaril.Proofs.SSA.StandardResetLoop.Script

/-! Transfer of replacement by a specification without choices.
Adapted from Neel Krishnaswami’s Ref/Replace and Silmaril’s StandardReset. -/

@[expose] public noncomputable section
namespace SSA.StandardResetLoop.Proofs
open StandardReset
open Ref Nom SepAlg Machine

variable {Γ : Ctx sig} {l : sig.LTy} {T : sig.Ty} {X : Type} [Nominal ℕ X]

private theorem spec_cut (P : Assn I Γ) (R : Assn I (T :: .base I.loc :: Γ))
    (r : RTm I (T :: Γ) l .reg) (γ : I.env Γ) :
    (RTm.exhale .unit P.wk (.new (.inhale T (R.ren Ren.wk.lift.lift)
      ((r.ren Ren.wk.lift).ren Ren.wk.lift)))).den γ =
      Tree.bind ((RTm.specTm P R).den γ) (fun x => r.den (γ,x)) := by
  simp only [RTm.den, Tree.bind_assoc, Tree.ret_bind, Model.val_var]
  congr 1
  funext x
  congr 1
  funext y
  congr 1
  funext z
  rw [RTm.den_ren, I.renEnv_lift, I.renEnv_wk, RTm.den_ren, I.renEnv_lift, I.renEnv_wk]
  rfl

theorem replacement {P F : Assn I Γ} {R : Assn I (T :: .base I.loc :: Γ)}
    {J : LTyR I Γ l} {c : RTm I Γ (.arr T) .reg} {ε : E.E Γ} (r : RTm I (T :: Γ) l .reg)
    (dc : Der sg E (.reg .tot (.arr T (Assn.ex ((R.ren Ren.swap).and Assn.fresh₂)) Fx.one) c P ε))
    (hc : Test (.reg .tot (.arr T (Assn.ex ((R.ren Ren.swap).and Assn.fresh₂)) Fx.one) c P ε))
    (hnb : E.pred .nb ε) (hp : ∀ γ, (P.sat γ).Subsingleton) (hnc : NoChoice R) :
    Test (.eqReg J (.slet (.lam r) c)
      (.exhale .unit P.wk (.new (.inhale T (R.ren Ren.wk.lift.lift)
        ((r.ren Ren.wk.lift).ren Ren.wk.lift)))) (P.star F)) := by
  have vc : ValidReg .tot _ c P (E.fx ε) := nominal_sound dc
  intro γ
  rw [spec_cut]
  refine Same.prefix ?_ (funSupports_cont r γ id (fun _ _ => rfl))
  rintro a ⟨p,f,hp',hf,hpf⟩ g w hj
  obtain ⟨fg,_,hfg⟩ := join_assoc hpf hj
  have hr := AgreeReg.replace equivariant noInvent w1 (F := F) Function.surjective_id vc hnb
    hp hnc (RTm.exit (.var .z)) γ a ⟨p,f,hp',hf,hpf⟩ g w hj
  rw [spec_cut] at hr
  have e : (fun x => (RTm.exit (I := I) (.var .z) : RTm I (T :: Γ) (.arr T) .reg).den (γ,x)) = Tree.ret := by
    funext x
    rw [RTm.den_exit,Model.val_var]
    rfl
  change I.M.out ((c.den γ).bind (fun x =>
    (RTm.exit (I := I) (.var .z) : RTm I (T :: Γ) (.arr T) .reg).den (γ,x))) w = _ at hr
  rw [e] at hr
  change I.M.out ((c.den γ).bind Tree.ret) w =
    I.M.out (((RTm.specTm P R).den γ).bind Tree.ret) w at hr
  rw [Tree.bind_ret,Tree.bind_ret] at hr
  exact quiet_eq (c.supports_den γ) ((RTm.specTm P R).supports_den γ)
    (hc γ .nb hnb p hp' fg w hfg) ((spec_plain P hnc γ).quiet w)
    ((vc γ).triple p hp' fg w hfg).1 hr

end SSA.StandardResetLoop.Proofs
