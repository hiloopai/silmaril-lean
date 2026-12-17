module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankPrefix

/-!
# Returning factorizations of the observation and binary choice laws

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
The factorizations adapt Krishnaswami's proofs in
`SC/Conc/{LawAgree,Flip}.lean` at `311db28ddf11fee11b2e8cc2f9234134fc68839f`.
We retain the right prefix's well-foundedness for the mark comparison.
-/

public section

namespace SSA.Designated

open _root_.SSA.Ref (Three)


open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.MarkProofs

open SSA.Designated.Ref SSA.Pool.UniformSwap.Proofs

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

theorem choice_returns {X : Type} {a b : I.T X} (l : ReturnsTree a) (r : ReturnsTree b) :
    ReturnsTree (I.flipS.oplus a b) := by
  refine (ReturnsTree.op _).bind ?_
  intro x
  rcases I.flipS_cases x with rfl | rfl
  · rwa [I.flipS.pick_l]
  · rwa [I.flipS.pick_r]

theorem returns_observe (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)} {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) ξ.g l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top)) :
    ReturnsAt (.observe A P r) (r.gsubst₁ e) R := by
  refine fun γ q hq D hD hqD => ?_
  have hne : ((R).sat γ).Nonempty := ⟨q, hq⟩
  refine ⟨I.ty A, inferInstance, I.observe A (P.fam γ), Tree.ret (I.val e γ),
    fun a => r.den (γ, a),
    .ret _, den_observe P r γ, ?_, (supports_observe P γ).mono (Finset.coe_subset.2 hD),
    Machine.supports_ret_of_supp ((supp_val (I := I.toInterpretation) e γ).trans hD),
    (r.funSupports_body γ).mono (Finset.coe_subset.2 hD),
    fun _ _ => ?_⟩
  · rw [CTm.den_gsubst₁, Tree.thrF_ret, Tree.ret_bind]
  · exact Machine.agreeNom_observeD16 hW1 (hf γ hne) (state_mem_star (P := P.subst e) (hR γ hq)) D

theorem returns_observeDiscard (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty}
    (P : Assn I.toInterpretation (A :: Γ))
    {R : CAssn T Γ} (r : CTm T Γ ξ l .reg) : ReturnsAt (.observe A P r.wkG) r R := by
  refine fun γ q hq D hD hqD => ?_
  have hr : Supports (↑D : Set 𝔸) (r.den γ) :=
    (CTm.supports_den r γ).mono (Finset.coe_subset.2 hD)
  refine ⟨PUnit, inferInstance, Tree.bind (I.observe A (P.fam γ)) fun _ => Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, .ret _, ?_, ?_, ?_,
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl), fun π hπ _ => hr π hπ,
    fun hs _ => ?_⟩
  · rw [den_observe, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext x
    rw [CTm.den_wkG, Tree.thrF_ret, Tree.ret_bind]
  · rw [Tree.thrF_ret, Tree.ret_bind]
  · have h := Tree.supports_bind (s := (↑D : Set 𝔸)) (t := (↑D : Set 𝔸))
      ((supports_observe P γ).mono (Finset.coe_subset.2 hD))
      (fun π _ _ => Tree.smul_ret π _ :
        FunSupports (↑D : Set 𝔸) fun _ : I.ty A => (Tree.ret PUnit.unit : I.T PUnit))
    rwa [Set.union_self] at h
  · have hf := safeRet_observe_fun hs
    obtain ⟨e, he⟩ := safeRet_observe_inv hf hs
    exact Machine.agreeNom_observe_discard hW1 hf he D

theorem returns_flipDiscard (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    ReturnsAt (.op I.flip.op I.flip.unit r.wk) r P := by
  refine fun γ q _ D hD _ => ?_
  have hu : Supports (↑D : Set 𝔸) (Tree.ret PUnit.unit : I.T PUnit) :=
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl)
  refine ⟨PUnit, inferInstance, Tree.bind (Tree.op I.flipS.ch) fun _ => Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, .ret _, ?_, ?_,
    I.flipS.supports_bind fun π hπ _ => hu π hπ, hu, funSupports_const (supports_denD r γ hD),
    fun _ _ => I.flipS.agreeNom_discard hu q.1.1⟩
  · rw [den_flip, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext b
    rw [Tree.thrF_ret, Tree.ret_bind, den_lam_apply, CTm.den_wk]
  · rw [Tree.thrF_ret, Tree.ret_bind]

theorem returns_flipSwap (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    ReturnsAt (CTm.choice r r') (CTm.choice r' r) P := by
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
    I.flipS.pick (r.den γ) (r'.den γ), (ReturnsTree.op _).bind (fun _ => .ret _),
    CTm.den_choice r r' γ, ?_, supports_flip D,
    I.flipS.supports_bind (I.flipS.funSupports_swap hret),
    I.flipS.funSupports_pick (supports_denD r γ hD) (supports_denD r' γ hD), fun _ _ => key⟩
  rw [CTm.den_choice, Tree.thrF_bind]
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

theorem returns_flipAssoc (r₁ r₂ r₃ : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    ReturnsAt (CTm.choice (CTm.choice r₁ r₂) r₃) (CTm.choice r₁ (CTm.choice r₂ r₃)) P := by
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
    Three.pick (r₁.den γ) (r₂.den γ) (r₃.den γ),
    choice_returns (.ret _) (choice_returns (.ret _) (.ret _)), ?_, ?_,
    I.flipS.supports_oplus (I.flipS.supports_oplus (h3 _) (h3 _)) (h3 _),
    I.flipS.supports_oplus (h3 _) (I.flipS.supports_oplus (h3 _) (h3 _)), hk,
    fun _ _ => I.flipS.agreeNom_assoc (h3 _) (h3 _) (h3 _) q.1.1⟩
  · rw [CTm.den_choice, CTm.den_choice, thrF_oplus_bind, thrF_oplus_bind, Tree.thrF_ret,
      Tree.thrF_ret, Tree.thrF_ret, Tree.ret_bind, Tree.ret_bind, Tree.ret_bind]
    rfl
  · rw [CTm.den_choice, CTm.den_choice, thrF_oplus_bind, thrF_oplus_bind, Tree.thrF_ret,
      Tree.thrF_ret, Tree.thrF_ret, Tree.ret_bind, Tree.ret_bind, Tree.ret_bind]
    rfl

theorem returns_flipCommute (g : S.EOp) (u : Tm S .pure ξ.ctx (S.esrc g))
    (r : CTm T (S.etrg g :: S.etrg I.flip.op :: Γ) ξ.c.c l .reg) (P : CAssn T Γ) :
    ReturnsAt (.op I.flip.op I.flip.unit (.op g u.wk r))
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
    (ReturnsTree.op _).bind (fun _ => (ReturnsTree.op _).bind (fun _ => .ret _)),
    ?_, ?_, supports_two sA sB, supports_two' sA sB,
    funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD, fun _ _ => ?_⟩
  · refine Eq.trans ?_ (bind_two (T := T) (Tree.op I.flipS.ch) (I.act g (I.val u.lg γ))
      fun p => r.den (((γ, p.1), p.2) : I.env (S.etrg g :: S.etrg I.flip.op :: Γ)))
    rw [den_flip]
    congr 1
    funext x
    rw [den_lam_apply, den_op, Interpretation.val_lg_wk]
    rfl
  · refine Eq.trans ?_ (bind_two' (T := T) (Tree.op I.flipS.ch) (I.act g (I.val u.lg γ))
      fun p => r.den (((γ, p.1), p.2) : I.env (S.etrg g :: S.etrg I.flip.op :: Γ)))
    rw [den_op]
    congr 1
    funext y
    rw [den_lam_apply, den_flip]
    congr 1
    funext x
    rw [den_lam_apply, den_swap]
  · exact I.flipS.agreeNom_comm_two
      (b := (⟨.inl g, I.val u.lg γ⟩ : I.sig.Act)) (f := Prod.mk)
      (fun _ _ _ => rfl) sB q.1.1

end SC.MarkProofs

end SSA.Designated
