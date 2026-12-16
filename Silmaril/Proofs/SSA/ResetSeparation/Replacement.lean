module

public import Silmaril.Proofs.SSA.ResetSeparation.Plain

/-! Effect-dependent replacement for the test. Neel Krishnaswami's
Ref/Replace supplies the unique nominal outcome and the prefix equations. -/

@[expose] public noncomputable section
namespace SSA.ResetSeparation.Proofs
open Ref Nom SepAlg Machine

variable {Γ : Ctx sig} {l : sig.LTy} {T : sig.Ty} {X : Type} [Nominal ℕ X]

abbrev inh (T : sig.Ty) (F : Fam ℕ (I.ty T) Token) : A := ⟨.inr (.inhale T),F⟩
abbrev exh (T : sig.Ty) (F : Fam ℕ (I.ty T) Token) : A := ⟨.inr (.exhale T),F⟩

private theorem nonfree {F : Fam ℕ (I.ty T) Token} (h : ¬ free (inh T F)) :
    (∀ x y, y ∈ F.sat x ↔ y ≠ .empty) ∧ Nonempty (I.ty T) := by
  have e : inh T F = fill ∨ inh T F = select := by
    simp only [free, not_and_or, not_not] at h
    exact h
  rcases e with e|e
  · have k := congrArg (fun a : A => a.kind) e
    cases k
    have h : F = (Q (Γ := [U])).fam .unit := by cases e; rfl
    rw [h]
    exact ⟨fun _ _ => Iff.rfl, ⟨.unit⟩⟩
  · have k := congrArg (fun a : A => a.kind) e
    cases k
    have h : F = (Q (Γ := [Bit])).fam .unit := by cases e; rfl
    rw [h]
    exact ⟨fun _ _ => Iff.rfl, ⟨.inl .unit⟩⟩

theorem free_empty {F : Fam ℕ (I.ty T) Token} (h : ∃ x, Token.empty ∈ F.sat x) :
    free (inh T F) := by
  by_contra e
  obtain ⟨x,h⟩ := h
  exact ((nonfree e).1 _ _).mp h rfl

theorem free_unique {F : Fam ℕ (I.ty T) Token} (h : ∀ x, (F.sat x).Subsingleton) :
    free (inh T F) := by
  by_contra e
  obtain ⟨f,⟨x⟩⟩ := nonfree e
  cases h x ((f _ .red).mpr (by decide)) ((f _ .blue).mpr (by decide))

theorem plain_exhale (T : sig.Ty) (F : Fam ℕ (I.ty T) Token) : Plain (I.exhale T F) := by
  apply Acts.op
  constructor <;> intro e <;> cases congrArg (fun a : A => a.kind) e

theorem plain_new : Plain I.new := by
  apply Acts.op
  constructor <;> intro e <;> cases congrArg (fun a : A => a.kind) e

theorem plain_observe (T : sig.Ty) (F : Fam ℕ (I.ty T) Token) : Plain (I.observe T F) := by
  apply Acts.op
  constructor <;> intro e <;> cases congrArg (fun a : A => a.kind) e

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

/-- Nonempty shadow execution, a unique visible outcome, and clock
preservation suffice. No reflection of arbitrary nondeterminism is needed. -/
theorem singleton_lift {c d : I.T X} {w i}
    (hc : ∃ D x v, aux.Exits c (.at w i) D x v)
    (hk : ∀ D x v, aux.Exits c (.at w i) D x v → ∃ r, v = .at r i)
    (hd : Plain d) (h : I.M.out c w = I.M.out d w) (hnf : ¬ I.M.Faults c w)
    (hnd : ¬ I.M.Diverges c w)
    (uniq : ∀ o p, I.M.ExitsTo d w o → I.M.ExitsTo d w p → o = p) :
    aux.out c (.at w i) = aux.out d (.at w i) := by
  obtain ⟨he,hv⟩ := (out_eq_iff'.mp h).2 hnf
  refine out_eq_of_exits (safe _ _) (safe _ _) (fun h => hnd (divergence_projects h))
    (fun h => hnd (hv.mpr (divergence_projects h))) ?_
  intro o
  constructor
  · rintro ⟨D,x,v,hx,rfl⟩
    obtain ⟨r,rfl⟩ := hk _ _ _ hx
    exact lift_exitsTo hd ((he _).mp (project_exitsTo ⟨_,_,_,hx,rfl⟩))
  · rintro ⟨D,x,v,hx,rfl⟩
    obtain ⟨r,rfl⟩ := hd.keeps hx
    obtain ⟨F,y,u,hy⟩ := hc
    obtain ⟨s,rfl⟩ := hk _ _ _ hy
    have eq := uniq _ _ (project_exitsTo ⟨_,_,_,hx,rfl⟩)
      ((he _).mp (project_exitsTo ⟨_,_,_,hy,rfl⟩))
    exact ⟨_,_,_,hy,liftRes eq i⟩

theorem replacement {P F : Assn I Γ} {R : Assn I (T :: .base I.loc :: Γ)}
    {J : LTyR I Γ l} {c : RTm I Γ (.arr T) .reg} {ε : E.E Γ} (r : RTm I (T :: Γ) l .reg)
    (dc : Der sg E (.reg .tot (.arr T (Assn.ex ((R.ren Ren.swap).and Assn.fresh₂)) Fx.one) c P ε))
    (hc : Test (.reg .tot (.arr T (Assn.ex ((R.ren Ren.swap).and Assn.fresh₂)) Fx.one) c P ε))
    (hnb : E.pred .nb ε) (hp : ∀ γ, (P.sat γ).Subsingleton) (hnc : NoChoice R) :
    Test (.eqReg J (.slet (.lam r) c)
      (.exhale .unit P.wk (.new (.inhale T (R.ren Ren.wk.lift.lift)
        ((r.ren Ren.wk.lift).ren Ren.wk.lift)))) (P.star F)) := by
  have vc : ValidReg .tot _ c P (E.fx ε) := nominal_sound dc
  intro γ g
  rw [spec_cut]
  refine Agree.prefix aux_equivariant aux_noInvent (c.supports_den γ)
    ((RTm.specTm P R).supports_den γ) (funSupports_cont r γ id (fun _ _ => rfl)) ?_
  rintro _ ⟨a,w,i,⟨p,f,hp',hf,hpf⟩,hj,rfl⟩ _ _ (⟨e,_⟩|⟨_,rfl⟩)
  · cases e
  obtain ⟨fg,_,hfg⟩ := join_assoc hpf hj
  have v : World.at w i ∈ pre fg (P.sat γ) := ⟨p,w,i,hp',hfg,rfl⟩
  obtain ⟨nd,nb⟩ := (hc γ fg).1.1.2 _ v _ _ (join_emp _)
  have hx := exists_exit aux_noInvent (c.supports_den γ) (safe _ _) nb nd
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
  refine singleton_lift hx ((hc γ fg).2 hnb w i v) (spec_plain P hnc γ) hr
    ((vc γ).triple p hp' fg w hfg).1 ((vc γ).1.2 p hp' fg w hfg).1 ?_
  intro o o' ho ho'
  have out := outIs_specTm (Q := R) equivariant noInvent w1 hp γ hp' hfg
  obtain ⟨_,_,_,_,a,b,d,e,rfl⟩ := specOut_canon w1 hnc ((out.2.2 _).mp ho)
  obtain ⟨_,_,_,_,a',b',d',e',rfl⟩ := specOut_canon w1 hnc ((out.2.2 _).mp ho')
  exact spec_unique w1 hnc a b a' b' d e d' e'

end SSA.ResetSeparation.Proofs
