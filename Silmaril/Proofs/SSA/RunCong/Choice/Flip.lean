module

public import Silmaril.SSA.RunCong.Choice.Defs

/-!
Krishnaswami’s five scheduler agreements from SC/Conc/Flip,
with run-validity premises on their base prefixes.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 8,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. Silmaril extension, 17 December 2026.
-/

public section

namespace SSA.Designated

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' u v : CTm T Γ ξ l .reg} {P : CAssn T Γ}

theorem RunChoice.agreeAt_flipDiscard_runs (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    AgreeAtRuns (.op I.flip.op I.flip.unit r.wk) r P := by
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
    rw [Tree.thrF_ret, Tree.ret_bind, den_lam_apply, CTm.den_wk]
  · rw [Tree.thrF_ret, Tree.ret_bind]

theorem RunChoice.agreeAt_choice_self_runs (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    AgreeAtRuns (CTm.choice r r) r P := by
  refine fun γ q _ D hD _ => ?_
  have hu : Supports (↑D : Set 𝔸) (Tree.ret PUnit.unit : I.T PUnit) :=
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl)
  refine ⟨PUnit, inferInstance, Tree.bind (Tree.op I.flipS.ch) fun _ => Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, ?_, ?_,
    I.flipS.supports_bind fun π hπ _ => hu π hπ, hu, funSupports_const (supports_denD r γ hD),
    fun _ _ => I.flipS.agreeNom_discard hu q.1.1⟩
  · rw [CTm.den_choice, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    refine funext fun (b : I.sig.R I.flipS.ch) => ?_
    rw [Tree.thrF_ret, Tree.ret_bind]
    rcases I.flipS_cases b with rfl | rfl
    · exact I.flipS.pick_l _ _
    · exact I.flipS.pick_r _ _
  · rw [Tree.thrF_ret, Tree.ret_bind]

theorem RunChoice.agreeAt_flipSwap_runs (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    AgreeAtRuns (CTm.choice r r') (CTm.choice r' r) P := by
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
    I.flipS.pick (r.den γ) (r'.den γ), CTm.den_choice r r' γ, ?_, supports_flip D,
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

theorem RunChoice.agreeAt_flipAssoc_runs (r₁ r₂ r₃ : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    AgreeAtRuns (CTm.choice (CTm.choice r₁ r₂) r₃) (CTm.choice r₁ (CTm.choice r₂ r₃)) P := by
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
  · rw [CTm.den_choice, CTm.den_choice, thrF_oplus_bind, thrF_oplus_bind, Tree.thrF_ret,
      Tree.thrF_ret, Tree.thrF_ret, Tree.ret_bind, Tree.ret_bind, Tree.ret_bind]
    rfl
  · rw [CTm.den_choice, CTm.den_choice, thrF_oplus_bind, thrF_oplus_bind, Tree.thrF_ret,
      Tree.thrF_ret, Tree.thrF_ret, Tree.ret_bind, Tree.ret_bind, Tree.ret_bind]
    rfl

theorem RunChoice.agreeAt_flipCommute_runs (g : S.EOp) (u : Tm S .pure ξ.ctx (S.esrc g))
    (r : CTm T (S.etrg g :: S.etrg I.flip.op :: Γ) ξ.c.c l .reg) (P : CAssn T Γ) :
    AgreeAtRuns (.op I.flip.op I.flip.unit (.op g u.wk r))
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

end Ref
end SSA.Designated
