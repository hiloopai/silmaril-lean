module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.FlipAx.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/FlipAx.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}

theorem proof_not_readOnly_flip : ¬ (model 𝔸).ReadOnly SEOpD16.flip := fun H =>
  not_deterministic_flip fun a w O hO o ho o' ho' => by
    obtain ⟨b, rfl⟩ := H a w O hO
    exact (Set.mem_singleton_iff.1 ho).trans (Set.mem_singleton_iff.1 ho').symm

theorem proof_den_flip' (r : CTm (thr 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg) (γ : (model 𝔸).env Γ) :
    (CTm.op SEOpD16.flip .unit r).den γ =
      Tree.bind (Tree.thrF (Tree.op (flipS 𝔸).ch)) ((CTm.lam r).den γ) :=
  den_flip (I := model 𝔸) r γ

theorem proof_val_flipNot (γ : (model 𝔸).env Γ) (b : (model 𝔸).ty (.sum .unit .unit)) :
    (model 𝔸).val flipNot ((γ, b) : (model 𝔸).env (.sum .unit .unit :: Γ)) = (flipS 𝔸).swap b := by
  rcases b with u | u
  · simp only [flipNot, Interpretation.val]
    exact (flipS 𝔸).swap_l.symm
  · simp only [flipNot, Interpretation.val]
    exact (flipS 𝔸).swap_r.symm

theorem proof_den_flipSwap (r : CTm (thr 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg) (γ : (model 𝔸).env Γ)
    (b : (model 𝔸).ty (.sum .unit .unit)) :
    (flipSwap r).den ((γ, b) : (model 𝔸).env (.sum .unit .unit :: Γ)) =
      r.den ((γ, (flipS 𝔸).swap b) : (model 𝔸).env (.sum .unit .unit :: Γ)) := by
  rw [flipSwap, Ref.CTm.den_substTop, flipNot_lg, proof_val_flipNot]

theorem proof_agreeAt_flipNot (r : CTm (thr 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg)
    (P : CAssn (thr 𝔸) Γ) :
    AgreeAt (.op SEOpD16.flip .unit r) (.op SEOpD16.flip .unit (flipSwap r)) P := by
  refine fun γ q _ D hD _ => ?_
  have hret : FunSupports (↑D : Set 𝔸)
      (fun b : (model 𝔸).sig.R (flipS 𝔸).ch => (Tree.ret b : (model 𝔸).T _)) :=
    fun π _ b => Tree.smul_ret π b
  have e : Tree.bind (Tree.op (flipS 𝔸).ch)
      (fun b : (model 𝔸).sig.R (flipS 𝔸).ch => (Tree.ret b : (model 𝔸).T _)) =
      Tree.op (flipS 𝔸).ch := Tree.bind_ret _
  have key := (flipS 𝔸).agreeNom_swap hret q.1.1
  rw [e] at key
  refine ⟨(model 𝔸).ty (.sum .unit .unit), inferInstance, Tree.op (flipS 𝔸).ch,
    Tree.bind (Tree.op (flipS 𝔸).ch) fun b => Tree.ret ((flipS 𝔸).swap b), (CTm.lam r).den γ,
    proof_den_flip' r γ, ?_, supports_flip D, (flipS 𝔸).supports_bind ((flipS 𝔸).funSupports_swap hret),
    funSupports_lam r γ hD, fun _ _ => key⟩
  rw [proof_den_flip', Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  refine funext fun (b : (model 𝔸).ty (.sum .unit .unit)) => ?_
  have e1 : (CTm.lam (flipSwap r)).den γ b =
      r.den ((γ, (flipS 𝔸).swap b) : (model 𝔸).env (.sum .unit .unit :: Γ)) :=
    (den_lam_apply (flipSwap r) γ b).trans (proof_den_flipSwap r γ b)
  have e2 : Tree.bind (Tree.thrF (Tree.ret ((flipS 𝔸).swap b))) ((CTm.lam r).den γ) =
      r.den ((γ, (flipS 𝔸).swap b) : (model 𝔸).env (.sum .unit .unit :: Γ)) :=
    (congrArg (fun t => Tree.bind t ((CTm.lam r).den γ)) (Tree.thrF_ret _)).trans
      ((Tree.ret_bind _ _).trans (den_lam_apply r γ _))
  exact e1.trans e2.symm

end SC.Std

end SSA.Designated
