module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqDet.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqUnif.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRefCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqDetLe.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

section Self

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  {L : LTyR T.parts Γ l}

include hW1 in
theorem proof_agreeAt_choice_selfRev (r : CTm T Γ l .reg) (P : CAssn T Γ) :
    AgreeAtRev (CTm.choice r r) r P := by
  refine fun γ q hq D hD hqD => ?_
  have hr : Supports (↑D : Set 𝔸) (r.den γ) :=
    (CTm.supports_den r γ).mono (Finset.coe_subset.2 hD)
  refine ⟨PUnit, inferInstance,
    Tree.bind (I.inhale (.sum .unit .unit) (choiceFam I γ)) fun _ => Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, ?_, ?_, ?_,
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl), fun π hπ _ => hr π hπ,
    fun _ _ => ?_⟩
  · rw [CTm.den_choice, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext b
    rw [Tree.thrF_ret, Tree.ret_bind]
    rcases b with u | u <;> rfl
  · rw [Tree.thrF_ret, Tree.ret_bind]
  · have h := Tree.supports_bind (s := (↑D : Set 𝔸)) (t := (↑D : Set 𝔸))
      ((supports_inhale (Assn.emp : Assn I (.sum .unit .unit :: Γ)) γ).mono
        (Finset.coe_subset.2 hD))
      (fun π _ _ => Tree.smul_ret π _ :
        FunSupports (↑D : Set 𝔸)
          fun _ : I.ty (.sum .unit .unit) => (Tree.ret PUnit.unit : I.T PUnit))
    rwa [Set.union_self] at h
  · exact Machine.agreeNom_op_discard (M := I.Mt) hW1
      (a := inhA (actSigOf S I.base) (.sum .unit .unit) (choiceFam I γ))
      (supp_subset fun _ _ => rfl) fun g w _ =>
        ⟨_, Machine.withGhostT_step_inhale _ w,
          ⟨_, mem_inhaleSet_choice (I := I) γ (.inl PUnit.unit) w⟩,
          fun B b w' hm _ hd => inhaleSet_choice_state (I := I) γ hm hd⟩

end Self

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {L : LTyR T.parts Γ l}

include hE hI hW1 hL

theorem CRefReg.proof_of_choiceRev {P : CAssn T Γ} {r r' : CTm T Γ l .reg} {L₂ : LTyR T.parts Γ l}
    {δ' : Fx} (hle : TEqAtRev L (CTm.choice r r') r' P)
    (heff' : CEffRegRev (EffSem.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det) :
    CRefReg r r' P := fun γ q hq D hD hqD =>
  (refNom_cut_choice r r' γ D q.1.1 (.inl PUnit.unit)).trans
    (Machine.TEqRev.refNom_cut (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
      (Model.mt_persAct hL hW1) (hle γ q hq D hD hqD)
      (Machine.PiSafeRev.det_ends (heff' .det hdet γ q hq D hD hqD)))

end Laws

end Ref

end SSA
