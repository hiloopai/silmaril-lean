module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqDet.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqUnif.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Flip.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqDetLe.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

theorem CTm9BA.proof_cut_den_choice (r r' : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) :
    Tree.cut ((CTm9BA.choice r r').den γ) =
      Tree.node (R := I.sig.R) I.flipS.ch
        fun b => Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) b) := by
  rw [CTm9BA.den_choice]
  have e1 := Tree.thrF_node (𝔸 := 𝔸) (Fml := T.Fml) (S := I.sig) I.flipS.ch Tree.ret
  refine (congrArg (fun t => Tree.cut (Tree.bind t (I.flipS.pick (r.den γ) (r'.den γ))))
    e1).trans ?_
  refine (congrArg Tree.cut (Tree.bind_node _ _ _)).trans ?_
  refine (Tree.cut_node _ _ _).trans ?_
  exact congrArg (Tree.node _) (funext fun b =>
    congrArg Tree.cut ((congrArg (fun t => Tree.bind t _) (Tree.thrF_ret b)).trans
      (Tree.ret_bind _ _)))

theorem proof_refNom_cut_choice9BA (r r' : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) (D : Finset 𝔸) (h : W) :
    I.Mt.RefNom D (Tree.cut (r.den γ)) (Tree.cut ((CTm9BA.choice r r').den γ)) h := by
  have hsup := Tree.supports_cut (𝔸 := 𝔸) (Fml := T.Fml) (CTm9BA.supports_den (CTm9BA.choice r r') γ)
  rw [CTm9BA.proof_cut_den_choice] at hsup ⊢
  have key : I.Mt.RefNom D (Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) I.flipS.l))
      (Tree.node (R := I.sig.R) I.flipS.ch
        fun b => Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) b)) h :=
    Machine.RefNom.of_step fun g w _ =>
      ModelD16.step_choice (fun b => Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) b)) hsup
        (Or.inl rfl) w
  rwa [I.flipS.pick_l] at key

theorem proof_refNom_cut_choice'9BA (r r' : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) (D : Finset 𝔸) (h : W) :
    I.Mt.RefNom D (Tree.cut (r'.den γ)) (Tree.cut ((CTm9BA.choice r r').den γ)) h := by
  have hsup := Tree.supports_cut (𝔸 := 𝔸) (Fml := T.Fml) (CTm9BA.supports_den (CTm9BA.choice r r') γ)
  rw [CTm9BA.proof_cut_den_choice] at hsup ⊢
  have key : I.Mt.RefNom D (Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) I.flipS.r))
      (Tree.node (R := I.sig.R) I.flipS.ch
        fun b => Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) b)) h :=
    Machine.RefNom.of_step fun g w _ =>
      ModelD16.step_choice (fun b => Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) b)) hsup
        (Or.inr rfl) w
  rwa [I.flipS.pick_r] at key

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {L : LTyRD16 T.parts Γ l}

include hE hI hW1 hL

theorem CRefReg9BA.proof_of_choice {P : CAssnD16 T Γ} {r r' : CTm9BA T Γ ξ l .reg} {L₂ : LTyRD16 T.parts Γ l}
    {δ' : Fx} (hle : TEqAt9BA L (CTm9BA.choice r r') r' P)
    (heff' : CEffReg9BA (EffSemD16.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det) :
    CRefReg9BA r r' P := fun γ q hq D hD hqD =>
  (proof_refNom_cut_choice9BA r r' γ D q.1.1).trans
    (Machine.TEqRev.refNom_cut (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) hW1
      (ModelD16.mt_persAct hL hW1) (hle γ q hq D hD hqD)
      (Machine.PiSafeRev.det_ends (heff' .det hdet γ q hq D hD hqD)))

end Laws

end Ref

end SSA
