module

public import Silmaril.Proofs.SSA.StandardReset.Trace

/-! Effect-dependent replacement for the test. Neel Krishnaswami's
Ref/Replace supplies the unique nominal outcome and the prefix equations. -/

@[expose] public noncomputable section
namespace SSA.StandardReset.Proofs
open Ref Nom SepAlg Machine

variable {Γ : Ctx sig} {l : sig.LTy} {T : sig.Ty} {X : Type} [Nominal ℕ X]

theorem mark_unit (F : Fam ℕ (I.ty U) W) : Mark (inh U F) ↔ Spread (F.sat .unit) := by
  refine ⟨?_,fun h => ⟨F,rfl,h⟩⟩
  rintro ⟨G,e,h⟩
  cases e
  exact h

theorem free_unique {F : Fam ℕ (I.ty T) W} (h : ∀ x, (F.sat x).Subsingleton) :
    free (inh T F) := by
  rintro ⟨G,e,s⟩
  cases congrArg (fun a : A => a.kind) e
  cases e
  exact s.1 (h .unit)

theorem free_exhale (F : Fam ℕ (I.ty T) W) : free (exh T F) := by
  rintro ⟨G,e,_⟩
  cases congrArg (fun a : A => a.kind) e

theorem plain_act (f : sig.EOp) (x : I.ty (sig.esrc f)) : Plain (I.act f x) := by
  apply Acts.op
  rintro ⟨G,e,_⟩
  cases congrArg (fun a : A => a.kind) e

theorem plain_exhale (T : sig.Ty) (F : Fam ℕ (I.ty T) W) : Plain (I.exhale T F) := by
  apply Acts.op
  rintro ⟨_,e,_⟩
  cases congrArg (fun a : A => a.kind) e

theorem plain_new : Plain I.new := by
  apply Acts.op
  rintro ⟨_,e,_⟩
  cases congrArg (fun a : A => a.kind) e

theorem plain_observe (T : sig.Ty) (F : Fam ℕ (I.ty T) W) : Plain (I.observe T F) := by
  apply Acts.op
  rintro ⟨_,e,_⟩
  cases congrArg (fun a : A => a.kind) e

theorem spec_plain (P : Assn I Γ) {R : Assn I (T :: .base I.loc :: Γ)}
    (h : NoChoice R) (γ : I.env Γ) : Plain ((RTm.specTm P R).den γ) := by
  refine Acts.bind (plain_exhale ..) fun v => Acts.bind plain_new fun n => ?_
  refine Acts.bind (Acts.op (free_unique (T := T) ?_)) (fun _ => Acts.ret _ _)
  intro x a ha b hb
  let env := I.renEnv (Ren.wk (A := .unit)).lift.lift
    ((((γ,v),I.ofName n),x) : I.env (T :: .base I.loc :: .unit :: Γ))
  exact h.heap env.1 env.2 env.2 a b ha hb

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
  refine Agree.prefix aux_equivariant aux_noInvent (c.supports_den γ)
    ((RTm.specTm P R).supports_den γ) (funSupports_cont r γ id (fun _ _ => rfl)) ?_
  rintro _ ⟨a,g,w,i,⟨p,f,hp',hf,hpf⟩,hj,rfl⟩ _ _ (⟨e,_⟩|⟨_,rfl⟩)
  · cases e
  obtain ⟨fg,_,hfg⟩ := join_assoc hpf hj
  have v : World.at w i ∈ pre (P.sat γ) := ⟨p,fg,w,i,hp',hfg,rfl⟩
  have hr := AgreeReg.replace equivariant noInvent w1 (F := F) Function.surjective_id vc hnb
    hp hnc (RTm.exit (.var .z)) γ a ⟨p,f,hp',hf,hpf⟩ g w hj
  rw [spec_cut] at hr
  have e : (fun x => (RTm.exit (I := I) (.var .z) : RTm I (T :: Γ) (.arr T) .reg).den (γ,x)) = Tree.ret := by
    funext x
    rw [RTm.den_exit,Model.val_var]
    rfl
  change I.M.out ((c.den γ).bind (fun x => (RTm.exit (I := I) (.var .z) : RTm I (T :: Γ) (.arr T) .reg).den (γ,x))) w = _ at hr
  rw [e] at hr
  change I.M.out ((c.den γ).bind Tree.ret) w =
    I.M.out (((RTm.specTm P R).den γ).bind Tree.ret) w at hr
  rw [Tree.bind_ret,Tree.bind_ret] at hr
  obtain ⟨he,hv⟩ := (out_eq_iff'.mp hr).2 ((vc γ).triple p hp' fg w hfg).1
  refine out_eq_iff'.mpr ⟨iff_of_false (safe _ _) (safe _ _),fun _ => ⟨?_,?_⟩⟩
  · intro o
    constructor
    · rintro ⟨D,x,z,hx,rfl⟩
      obtain ⟨q,rfl⟩ := (hc γ).2 hnb w i v _ _ _ hx
      exact lift_exitsTo (spec_plain P hnc γ) ((he _).mp (project_exitsTo ⟨_,_,_,hx,rfl⟩))
    · rintro ⟨D,x,z,hx,rfl⟩
      obtain ⟨q,rfl⟩ := (spec_plain P hnc γ).keeps hx
      obtain ⟨B,y,u,hu,eq⟩ := (he _).mpr (project_exitsTo ⟨_,_,_,hx,rfl⟩)
      obtain ⟨j,e⟩ := exits_lift hu i
      obtain ⟨_,k⟩ := (hc γ).2 hnb w i v _ _ _ e
      obtain rfl := (World.at.inj k).2
      exact ⟨_,_,_,e,liftRes eq _⟩
  · exact ⟨fun h => divergence_lifts (hv.mp (divergence_projects h)) i,
      fun h => divergence_lifts (hv.mpr (divergence_projects h)) i⟩

end SSA.StandardReset.Proofs
