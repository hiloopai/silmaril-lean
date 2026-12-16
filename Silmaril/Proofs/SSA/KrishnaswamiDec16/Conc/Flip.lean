module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Flip.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Flip.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

theorem CTmD16.proof_den_choice (r r' : CTmD16 T Γ l .reg) (γ : I.env Γ) :
    (CTmD16.choice r r').den γ =
      Tree.bind (Tree.thrF (Tree.op I.flipS.ch)) (I.flipS.pick (r.den γ) (r'.den γ)) := by
  rw [CTmD16.choice, den_flip]
  congr 1
  refine funext fun (b : I.ty (S.etrg I.flip.op)) => ?_
  rw [den_lam_applyD16]
  rcases I.flip_cases b with rfl | rfl
  · exact ((den_case_flip_l _ _ γ).trans ((CTmD16.den_wk _ _ _).trans (CTmD16.den_wk _ _ _))).trans
      (I.flipS.pick_l (r.den γ) (r'.den γ)).symm
  · exact ((den_case_flip_r _ _ γ).trans ((CTmD16.den_wk _ _ _).trans (CTmD16.den_wk _ _ _))).trans
      (I.flipS.pick_r (r.den γ) (r'.den γ)).symm

theorem proof_agreeAt_flipDiscard (r : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ) :
    AgreeAtD16 (.op I.flip.op I.flip.unit r.wk) r P := by
  refine fun γ q _ D hD _ => ?_
  have hu : Supports (↑D : Set 𝔸) (Tree.ret PUnit.unit : I.T PUnit) :=
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl)
  refine ⟨PUnit, inferInstance, Tree.bind (Tree.op I.flipS.ch) fun _ => Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, ?_, ?_,
    I.flipS.supports_bind fun π hπ _ => hu π hπ, hu, funSupports_const (supports_denD r γ hD),
    fun _ _ => I.flipS.agreeNom_discard hu q.1.1⟩
  · rw [den_flip, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext b
    rw [Tree.thrF_ret, Tree.ret_bind, den_lam_applyD16, CTmD16.den_wk]
  · rw [Tree.thrF_ret, Tree.ret_bind]

theorem proof_thrF_oplus_bind {X Y : Type} (c c' : I.T X) (K : X → T.Tr Y) :
    Tree.bind (Tree.thrF (Tree.bind (Tree.op I.flipS.ch) (I.flipS.pick c c'))) K =
      Tree.bind (Tree.thrF (Tree.op I.flipS.ch))
        (I.flipS.pick (Tree.bind (Tree.thrF c) K) (Tree.bind (Tree.thrF c') K)) := by
  rw [Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  funext b
  exact I.flipS.pick_map (fun t => Tree.bind (Tree.thrF t) K) c c' b

theorem proof_agreeAt_choice_selfD16 (r : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ) :
    AgreeAtD16 (CTmD16.choice r r) r P := by
  refine fun γ q _ D hD _ => ?_
  have hu : Supports (↑D : Set 𝔸) (Tree.ret PUnit.unit : I.T PUnit) :=
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl)
  refine ⟨PUnit, inferInstance, Tree.bind (Tree.op I.flipS.ch) fun _ => Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, ?_, ?_,
    I.flipS.supports_bind fun π hπ _ => hu π hπ, hu, funSupports_const (supports_denD r γ hD),
    fun _ _ => I.flipS.agreeNom_discard hu q.1.1⟩
  · rw [CTmD16.proof_den_choice, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    refine funext fun (b : I.sig.R I.flipS.ch) => ?_
    rw [Tree.thrF_ret, Tree.ret_bind]
    rcases I.flipS_cases b with rfl | rfl
    · exact I.flipS.pick_l _ _
    · exact I.flipS.pick_r _ _
  · rw [Tree.thrF_ret, Tree.ret_bind]

theorem proof_agreeAt_flipSwap (r r' : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ) :
    AgreeAtD16 (CTmD16.choice r r') (CTmD16.choice r' r) P := by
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
    I.flipS.pick (r.den γ) (r'.den γ), CTmD16.proof_den_choice r r' γ, ?_, supports_flip D,
    I.flipS.supports_bind (I.flipS.funSupports_swap hret),
    I.flipS.funSupports_pick (supports_denD r γ hD) (supports_denD r' γ hD), fun _ _ => key⟩
  rw [CTmD16.proof_den_choice, Tree.thrF_bind]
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

theorem proof_agreeAt_flipAssoc (r₁ r₂ r₃ : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ) :
    AgreeAtD16 (CTmD16.choice (CTmD16.choice r₁ r₂) r₃) (CTmD16.choice r₁ (CTmD16.choice r₂ r₃)) P := by
  refine fun γ q _ D hD _ => ?_
  let _ : Nominal 𝔸 Three := Nominal.discrete 𝔸 Three
  have h3 : ∀ i : Three, Supports (↑D : Set 𝔸) (Tree.ret i : I.T Three) :=
    fun i π _ => Tree.smul_ret π i
  have hk : FunSupports (↑D : Set 𝔸) (Three.pick (r₁.den γ) (r₂.den γ) (r₃.den γ)) := by
    intro π hπ i
    show π • Three.pick (r₁.den γ) (r₂.den γ) (r₃.den γ) i = Three.pick _ _ _ i
    cases i
    · exact supports_denD r₁ γ hD π hπ
    · exact supports_denD r₂ γ hD π hπ
    · exact supports_denD r₃ γ hD π hπ
  refine ⟨Three, inferInstance,
    I.flipS.oplus (I.flipS.oplus (Tree.ret .one) (Tree.ret .two)) (Tree.ret .three),
    I.flipS.oplus (Tree.ret .one) (I.flipS.oplus (Tree.ret .two) (Tree.ret .three)),
    Three.pick (r₁.den γ) (r₂.den γ) (r₃.den γ), ?_, ?_,
    I.flipS.supports_oplus (I.flipS.supports_oplus (h3 _) (h3 _)) (h3 _),
    I.flipS.supports_oplus (h3 _) (I.flipS.supports_oplus (h3 _) (h3 _)), hk,
    fun _ _ => I.flipS.agreeNom_assoc (h3 _) (h3 _) (h3 _) q.1.1⟩
  · rw [CTmD16.proof_den_choice, CTmD16.proof_den_choice, proof_thrF_oplus_bind, proof_thrF_oplus_bind, Tree.thrF_ret,
      Tree.thrF_ret, Tree.thrF_ret, Tree.ret_bind, Tree.ret_bind, Tree.ret_bind]
    rfl
  · rw [CTmD16.proof_den_choice, CTmD16.proof_den_choice, proof_thrF_oplus_bind, proof_thrF_oplus_bind, Tree.thrF_ret,
      Tree.thrF_ret, Tree.thrF_ret, Tree.ret_bind, Tree.ret_bind, Tree.ret_bind]
    rfl

theorem proof_agreeAt_flipCommute (g : S.EOp) (u : Tm S .pure Γ (S.esrc g))
    (r : CTmD16 T (S.etrg g :: S.etrg I.flip.op :: Γ) l .reg) (P : CAssnD16 T Γ) :
    AgreeAtD16 (.op I.flip.op I.flip.unit (.op g u.wk r))
      (.op g u (.op I.flip.op I.flip.unit (r.ren Ren.swap))) P := by
  refine fun γ q _ D hD _ => ?_
  have sA : Supports (↑D : Set 𝔸) (Tree.op I.flipS.ch : I.T (I.ty (S.etrg I.flip.op))) :=
    supports_flip D
  have sB := I.supports_actD g u γ hD
  refine ⟨I.ty (S.etrg I.flip.op) × I.ty (S.etrg g), inferInstance,
    Tree.bind (Tree.op I.flipS.ch : I.T (I.ty (S.etrg I.flip.op))) fun x =>
      Tree.bind (I.act g (I.val u γ)) fun y => Tree.ret (x, y),
    Tree.bind (I.act g (I.val u γ)) fun y =>
      Tree.bind (Tree.op I.flipS.ch : I.T (I.ty (S.etrg I.flip.op))) fun x => Tree.ret (x, y),
    fun p => r.den (((γ, p.1), p.2) : I.env (S.etrg g :: S.etrg I.flip.op :: Γ)),
    ?_, ?_, supports_twoD16 sA sB, supports_two'D16 sA sB,
    funSupports_ccont₂D16 r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD, fun _ _ => ?_⟩
  · refine Eq.trans ?_ (bind_twoD16 (T := T) (Tree.op I.flipS.ch) (I.act g (I.val u γ))
      fun p => r.den (((γ, p.1), p.2) : I.env (S.etrg g :: S.etrg I.flip.op :: Γ)))
    rw [den_flip]
    congr 1
    funext x
    rw [den_lam_applyD16, den_opD16, val_wk'D16]
    rfl
  · refine Eq.trans ?_ (bind_two'D16 (T := T) (Tree.op I.flipS.ch) (I.act g (I.val u γ))
      fun p => r.den (((γ, p.1), p.2) : I.env (S.etrg g :: S.etrg I.flip.op :: Γ)))
    rw [den_opD16]
    congr 1
    funext y
    rw [den_lam_applyD16, den_flip]
    congr 1
    funext x
    rw [den_lam_applyD16, den_swapD16]
  · exact I.flipS.agreeNom_comm_two
      (b := (⟨.inl g, I.val u γ⟩ : I.sig.Act)) (f := Prod.mk)
      (fun _ _ _ => rfl) sB q.1.1

end Ref

end SSA
