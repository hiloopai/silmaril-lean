module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqDet.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Par.GhostAlong.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Flip.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqDetLe.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

theorem CTmD16.proof_cut_den_choice (r r' : CTmD16 T Γ l .reg) (γ : I.env Γ) :
    Tree.cut ((CTmD16.choice r r').den γ) =
      Tree.node (R := I.sig.R) I.flipS.ch
        fun b => Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) b) := by
  rw [CTmD16.den_choice]
  have e1 := Tree.thrF_node (𝔸 := 𝔸) (Fml := T.Fml) (S := I.sig) I.flipS.ch Tree.ret
  refine (congrArg (fun t => Tree.cut (Tree.bind t (I.flipS.pick (r.den γ) (r'.den γ))))
    e1).trans ?_
  refine (congrArg Tree.cut (Tree.bind_node _ _ _)).trans ?_
  refine (Tree.cut_node _ _ _).trans ?_
  exact congrArg (Tree.node _) (funext fun b =>
    congrArg Tree.cut ((congrArg (fun t => Tree.bind t _) (Tree.thrF_ret b)).trans
      (Tree.ret_bind _ _)))

theorem ModelD16.proof_step_choice {X : Type} [Nominal 𝔸 X] (κ : I.sig.R I.flipS.ch → Tree I.sig.R X)
    {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) (Tree.node (R := I.sig.R) I.flipS.ch κ))
    {b : I.sig.R I.flipS.ch} (hb : b = I.flipS.l ∨ b = I.flipS.r) (w : W) :
    I.Mt.Step (Tree.node (R := I.sig.R) I.flipS.ch κ) w ∅ (κ b) w := by
  refine ⟨I.flipS.ch, κ, _, b, rfl, I.flipS.step_eq w, ?_, Finset.empty_subset _,
    ⟨s, hs, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _, rfl⟩
  rcases hb with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem proof_refNom_cut_choiceD16 (r r' : CTmD16 T Γ l .reg) (γ : I.env Γ) (D : Finset 𝔸) (h : W) :
    I.Mt.RefNom D (Tree.cut (r.den γ)) (Tree.cut ((CTmD16.choice r r').den γ)) h := by
  have hsup := Tree.supports_cut (𝔸 := 𝔸) (Fml := T.Fml) (CTmD16.supports_den (CTmD16.choice r r') γ)
  rw [CTmD16.proof_cut_den_choice] at hsup ⊢
  have key : I.Mt.RefNom D (Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) I.flipS.l))
      (Tree.node (R := I.sig.R) I.flipS.ch
        fun b => Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) b)) h :=
    Machine.RefNom.of_step fun g w _ =>
      ModelD16.proof_step_choice (fun b => Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) b)) hsup
        (Or.inl rfl) w
  rwa [I.flipS.pick_l] at key

theorem proof_refNom_cut_choice' (r r' : CTmD16 T Γ l .reg) (γ : I.env Γ) (D : Finset 𝔸) (h : W) :
    I.Mt.RefNom D (Tree.cut (r'.den γ)) (Tree.cut ((CTmD16.choice r r').den γ)) h := by
  have hsup := Tree.supports_cut (𝔸 := 𝔸) (Fml := T.Fml) (CTmD16.supports_den (CTmD16.choice r r') γ)
  rw [CTmD16.proof_cut_den_choice] at hsup ⊢
  have key : I.Mt.RefNom D (Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) I.flipS.r))
      (Tree.node (R := I.sig.R) I.flipS.ch
        fun b => Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) b)) h :=
    Machine.RefNom.of_step fun g w _ =>
      ModelD16.proof_step_choice (fun b => Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) b)) hsup
        (Or.inr rfl) w
  rwa [I.flipS.pick_r] at key

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {L : LTyRD16 T.parts Γ l}

include hE hI hW1 hL

theorem CRefRegD16.proof_of_choice {P : CAssnD16 T Γ} {r r' : CTmD16 T Γ l .reg} {L₂ : LTyRD16 T.parts Γ l}
    {δ' : Fx} (hle : TEqAtD16 L (CTmD16.choice r r') r' P)
    (heff' : CEffRegD16 (EffSemD16.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det) :
    CRefRegD16 r r' P := fun γ q hq D hD hqD =>
  (proof_refNom_cut_choiceD16 r r' γ D q.1.1).trans
    (Machine.TEqRev.refNom_cut (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) hW1
      (ModelD16.mt_persAct hL hW1) (hle γ q hq D hD hqD)
      (Machine.PiSafeRev.det_ends (heff' .det hdet γ q hq D hD hqD)))

end Laws

end Ref

end SSA
