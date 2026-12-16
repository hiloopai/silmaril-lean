module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Flip.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.LawAgree.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.TermPure.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Flip.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

theorem proof_act_flip_lg (γ : I.env Γ) :
    I.act I.flip.op (I.val (Tm.lg (c := ξ) I.flip.unit) γ) = Tree.op I.flipS.ch := by
  rw [I.val_lg]
  exact act_flip _

theorem proof_den_flip9BA (r : CTm9BA T (S.etrg I.flip.op :: Γ) ξ.c l .reg) (γ : I.env Γ) :
    (CTm9BA.op I.flip.op I.flip.unit r).den γ =
      Tree.bind (Tree.thrF (Tree.op I.flipS.ch)) ((CTm9BA.lam r).den γ) :=
  (den_op9BA _ r γ).trans
    (congrArg (fun t => Tree.bind (Tree.thrF t) ((CTm9BA.lam r).den γ)) (proof_act_flip_lg γ))

theorem proof_supports_denD9BA (r : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    Supports (↑D : Set 𝔸) (r.den γ) :=
  (CTm9BA.supports_den r γ).mono (Finset.coe_subset.2 hD)

theorem proof_val_flip_scrut_lg_l (γ : I.env Γ) :
    I.val (Tm.lg (c := ξ.c) I.flip.scrut) ((γ, I.sched.l) : I.env (S.etrg I.flip.op :: Γ)) =
      Sum.inl PUnit.unit := by
  rw [I.val_lg]
  exact (congrArg (I.val I.flip.scrut) (I.cenv_c ξ γ _)).trans (I.val_flip_scrut_l _)

theorem proof_val_flip_scrut_lg_r (γ : I.env Γ) :
    I.val (Tm.lg (c := ξ.c) I.flip.scrut) ((γ, I.sched.r) : I.env (S.etrg I.flip.op :: Γ)) =
      Sum.inr PUnit.unit := by
  rw [I.val_lg]
  exact (congrArg (I.val I.flip.scrut) (I.cenv_c ξ γ _)).trans (I.val_flip_scrut_r _)

theorem proof_den_case_flip_l9BA (r₁ r₂ : CTm9BA T (.unit :: S.etrg I.flip.op :: Γ) ξ.c.c l .reg) (γ : I.env Γ)
    :
    (CTm9BA.case I.flip.scrut r₁ r₂).den ((γ, I.sched.l) : I.env (S.etrg I.flip.op :: Γ)) =
      r₁.den (((γ, I.sched.l), PUnit.unit) : I.env (.unit :: S.etrg I.flip.op :: Γ)) := by
  simp only [CTm9BA.den, proof_val_flip_scrut_lg_l (ξ := ξ) γ]

theorem proof_den_case_flip_r9BA (r₁ r₂ : CTm9BA T (.unit :: S.etrg I.flip.op :: Γ) ξ.c.c l .reg) (γ : I.env Γ)
    :
    (CTm9BA.case I.flip.scrut r₁ r₂).den ((γ, I.sched.r) : I.env (S.etrg I.flip.op :: Γ)) =
      r₂.den (((γ, I.sched.r), PUnit.unit) : I.env (.unit :: S.etrg I.flip.op :: Γ)) := by
  simp only [CTm9BA.den, proof_val_flip_scrut_lg_r (ξ := ξ) γ]

theorem CTm9BA.proof_den_choice (r r' : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm9BA.choice r r').den γ =
      Tree.bind (Tree.thrF (Tree.op I.flipS.ch)) (I.flipS.pick (r.den γ) (r'.den γ)) := by
  rw [CTm9BA.choice, proof_den_flip9BA]
  congr 1
  refine funext fun (b : I.ty (S.etrg I.flip.op)) => ?_
  rw [den_lam_apply9BA]
  rcases I.flip_cases b with rfl | rfl
  · exact ((proof_den_case_flip_l9BA _ _ γ).trans ((CTm9BA.den_wk _ _ _).trans (CTm9BA.den_wk _ _ _))).trans
      (I.flipS.pick_l (r.den γ) (r'.den γ)).symm
  · exact ((proof_den_case_flip_r9BA _ _ γ).trans ((CTm9BA.den_wk _ _ _).trans (CTm9BA.den_wk _ _ _))).trans
      (I.flipS.pick_r (r.den γ) (r'.den γ)).symm

theorem proof_agreeAt_flipDiscard9BA (r : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) :
    AgreeAt9BA (.op I.flip.op I.flip.unit r.wk) r P := by
  refine fun γ q _ D hD _ => ?_
  have hu : Supports (↑D : Set 𝔸) (Tree.ret PUnit.unit : I.T PUnit) :=
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl)
  refine ⟨PUnit, inferInstance, Tree.bind (Tree.op I.flipS.ch) fun _ => Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, ?_, ?_,
    I.flipS.supports_bind fun π hπ _ => hu π hπ, hu, funSupports_const (proof_supports_denD9BA r γ hD),
    fun _ _ => I.flipS.agreeNom_discard hu q.1.1⟩
  · rw [proof_den_flip9BA, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext b
    rw [Tree.thrF_ret, Tree.ret_bind, den_lam_apply9BA, CTm9BA.den_wk]
  · rw [Tree.thrF_ret, Tree.ret_bind]

theorem proof_agreeAt_choice_self9BA (r : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) :
    AgreeAt9BA (CTm9BA.choice r r) r P := by
  refine fun γ q _ D hD _ => ?_
  have hu : Supports (↑D : Set 𝔸) (Tree.ret PUnit.unit : I.T PUnit) :=
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl)
  refine ⟨PUnit, inferInstance, Tree.bind (Tree.op I.flipS.ch) fun _ => Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, ?_, ?_,
    I.flipS.supports_bind fun π hπ _ => hu π hπ, hu, funSupports_const (proof_supports_denD9BA r γ hD),
    fun _ _ => I.flipS.agreeNom_discard hu q.1.1⟩
  · rw [CTm9BA.proof_den_choice, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    refine funext fun (b : I.sig.R I.flipS.ch) => ?_
    rw [Tree.thrF_ret, Tree.ret_bind]
    rcases I.flipS_cases b with rfl | rfl
    · exact I.flipS.pick_l _ _
    · exact I.flipS.pick_r _ _
  · rw [Tree.thrF_ret, Tree.ret_bind]

theorem proof_agreeAt_flipSwap9BA (r r' : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) :
    AgreeAt9BA (CTm9BA.choice r r') (CTm9BA.choice r' r) P := by
  refine fun γ q _ D hD _ => ?_
  have hret : FunSupports (↑D : Set 𝔸)
      (fun b : I.sig.R I.flipS.ch => (Tree.ret b : I.T _)) :=
    fun π _ b => Tree.smul_ret π b
  have e : Tree.bind (Tree.op I.flipS.ch)
      (fun b : I.sig.R I.flipS.ch => (Tree.ret b : I.T _)) =
      Tree.op I.flipS.ch := Tree.bind_ret _
  have key := I.flipS.agreeNom_swap hret q.1.1
  rw [e] at key
  refine ⟨I.sig.R I.flipS.ch, inferInstance, Tree.op I.flipS.ch,
    Tree.bind (Tree.op I.flipS.ch) fun b => Tree.ret (I.flipS.swap b),
    I.flipS.pick (r.den γ) (r'.den γ), CTm9BA.proof_den_choice r r' γ, ?_, supports_flip D,
    I.flipS.supports_bind (I.flipS.funSupports_swap hret),
    I.flipS.funSupports_pick (proof_supports_denD9BA r γ hD) (proof_supports_denD9BA r' γ hD), fun _ _ => key⟩
  rw [CTm9BA.proof_den_choice, Tree.thrF_bind]
  refine Eq.trans ?_ (Tree.bind_assoc _ _ _).symm
  congr 1
  refine funext fun (b : I.sig.R I.flipS.ch) => ?_
  have e2 : Tree.bind (Tree.thrF (Tree.ret (I.flipS.swap b)))
      (I.flipS.pick (r.den γ) (r'.den γ)) =
      I.flipS.pick (r.den γ) (r'.den γ) (I.flipS.swap b) :=
    (congrArg (fun t => Tree.bind t (I.flipS.pick (r.den γ) (r'.den γ)))
      (Tree.thrF_ret _)).trans (Tree.ret_bind _ _)
  refine Eq.trans ?_ e2.symm
  rcases I.flipS_cases b with rfl | rfl
  · rw [I.flipS.swap_l, I.flipS.pick_l, I.flipS.pick_r]
  · rw [I.flipS.swap_r, I.flipS.pick_l, I.flipS.pick_r]

theorem proof_agreeAt_flipAssoc9BA (r₁ r₂ r₃ : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) :
    AgreeAt9BA (CTm9BA.choice (CTm9BA.choice r₁ r₂) r₃) (CTm9BA.choice r₁ (CTm9BA.choice r₂ r₃)) P := by
  refine fun γ q _ D hD _ => ?_
  let _ : Nominal 𝔸 Three := Nominal.discrete 𝔸 Three
  have h3 : ∀ i : Three, Supports (↑D : Set 𝔸) (Tree.ret i : I.T Three) :=
    fun i π _ => Tree.smul_ret π i
  have hk : FunSupports (↑D : Set 𝔸) (Three.pick (r₁.den γ) (r₂.den γ) (r₃.den γ)) := by
    intro π hπ i
    show π • Three.pick (r₁.den γ) (r₂.den γ) (r₃.den γ) i = Three.pick _ _ _ i
    cases i
    · exact proof_supports_denD9BA r₁ γ hD π hπ
    · exact proof_supports_denD9BA r₂ γ hD π hπ
    · exact proof_supports_denD9BA r₃ γ hD π hπ
  refine ⟨Three, inferInstance,
    I.flipS.oplus (I.flipS.oplus (Tree.ret .one) (Tree.ret .two)) (Tree.ret .three),
    I.flipS.oplus (Tree.ret .one) (I.flipS.oplus (Tree.ret .two) (Tree.ret .three)),
    Three.pick (r₁.den γ) (r₂.den γ) (r₃.den γ), ?_, ?_,
    I.flipS.supports_oplus (I.flipS.supports_oplus (h3 _) (h3 _)) (h3 _),
    I.flipS.supports_oplus (h3 _) (I.flipS.supports_oplus (h3 _) (h3 _)), hk,
    fun _ _ => I.flipS.agreeNom_assoc (h3 _) (h3 _) (h3 _) q.1.1⟩
  · rw [CTm9BA.proof_den_choice, CTm9BA.proof_den_choice, thrF_oplus_bind, thrF_oplus_bind, Tree.thrF_ret,
      Tree.thrF_ret, Tree.thrF_ret, Tree.ret_bind, Tree.ret_bind, Tree.ret_bind]
    rfl
  · rw [CTm9BA.proof_den_choice, CTm9BA.proof_den_choice, thrF_oplus_bind, thrF_oplus_bind, Tree.thrF_ret,
      Tree.thrF_ret, Tree.thrF_ret, Tree.ret_bind, Tree.ret_bind, Tree.ret_bind]
    rfl

theorem proof_agreeAt_flipCommute9BA (g : S.EOp) (u : Tm S .pure ξ.ctx (S.esrc g))
    (r : CTm9BA T (S.etrg g :: S.etrg I.flip.op :: Γ) ξ.c.c l .reg) (P : CAssnD16 T Γ) :
    AgreeAt9BA (.op I.flip.op I.flip.unit (.op g u.wk r))
      (.op g u (.op I.flip.op I.flip.unit (r.ren MRen.swap9BA))) P := by
  refine fun γ q _ D hD _ => ?_
  have sA : Supports (↑D : Set 𝔸) (Tree.op I.flipS.ch : I.T (I.ty (S.etrg I.flip.op))) :=
    supports_flip D
  have sB := I.supports_actD g u.lg γ hD
  refine ⟨I.ty (S.etrg I.flip.op) × I.ty (S.etrg g), inferInstance,
    Tree.bind (Tree.op I.flipS.ch : I.T (I.ty (S.etrg I.flip.op))) fun x =>
      Tree.bind (I.act g (I.val u.lg γ)) fun y => Tree.ret (x, y),
    Tree.bind (I.act g (I.val u.lg γ)) fun y =>
      Tree.bind (Tree.op I.flipS.ch : I.T (I.ty (S.etrg I.flip.op))) fun x => Tree.ret (x, y),
    fun p => r.den (((γ, p.1), p.2) : I.env (S.etrg g :: S.etrg I.flip.op :: Γ)),
    ?_, ?_, supports_twoD16 sA sB, supports_two'D16 sA sB,
    funSupports_ccont₂9BA r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD, fun _ _ => ?_⟩
  · refine Eq.trans ?_ (bind_twoD16 (T := T) (Tree.op I.flipS.ch) (I.act g (I.val u.lg γ))
      fun p => r.den (((γ, p.1), p.2) : I.env (S.etrg g :: S.etrg I.flip.op :: Γ)))
    rw [proof_den_flip9BA]
    congr 1
    funext x
    rw [den_lam_apply9BA, den_op9BA, ModelD16.val_lg_wk]
    rfl
  · refine Eq.trans ?_ (bind_two'D16 (T := T) (Tree.op I.flipS.ch) (I.act g (I.val u.lg γ))
      fun p => r.den (((γ, p.1), p.2) : I.env (S.etrg g :: S.etrg I.flip.op :: Γ)))
    rw [den_op9BA]
    congr 1
    funext y
    rw [den_lam_apply9BA, proof_den_flip9BA]
    congr 1
    funext x
    rw [den_lam_apply9BA, den_swap9BA]
  · exact I.flipS.agreeNom_comm_two
      (b := (⟨.inl g, I.val u.lg γ⟩ : I.sig.Act)) (f := Prod.mk)
      (fun _ _ _ => rfl) sB q.1.1

end Ref

end SSA
