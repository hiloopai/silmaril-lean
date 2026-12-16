module

public import Silmaril.SSA.KrishnaswamiDec16.Std.FlipAx.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/FlipAx.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {k : sigD16.LTy}

theorem proof_not_readOnly_flip : ¬ (modelD16 𝔸).ReadOnly SEOpD16.flip := fun H =>
  not_deterministic_flip fun a w O hO o ho o' ho' => by
    obtain ⟨b, rfl⟩ := H a w O hO
    exact (Set.mem_singleton_iff.1 ho).trans (Set.mem_singleton_iff.1 ho').symm

theorem proof_den_flip' (r : CTmD16 (thrD16 𝔸) (.sum .unit .unit :: Γ) k .reg) (γ : (modelD16 𝔸).env Γ) :
    (CTmD16.op SEOpD16.flip .unit r).den γ =
      Tree.bind (Tree.thrF (Tree.op (flipS 𝔸).ch)) ((CTmD16.lam r).den γ) :=
  den_flip (I := modelD16 𝔸) r γ

theorem proof_val_flipNot (γ : (modelD16 𝔸).env Γ) (b : (modelD16 𝔸).ty (.sum .unit .unit)) :
    (modelD16 𝔸).val flipNot ((γ, b) : (modelD16 𝔸).env (.sum .unit .unit :: Γ)) = (flipS 𝔸).swap b := by
  rcases b with u | u
  · simp only [flipNot, ModelD16.val]
    exact (flipS 𝔸).swap_l.symm
  · simp only [flipNot, ModelD16.val]
    exact (flipS 𝔸).swap_r.symm

theorem proof_den_flipSwap (r : CTmD16 (thrD16 𝔸) (.sum .unit .unit :: Γ) k .reg) (γ : (modelD16 𝔸).env Γ)
    (b : (modelD16 𝔸).ty (.sum .unit .unit)) :
    (flipSwap r).den ((γ, b) : (modelD16 𝔸).env (.sum .unit .unit :: Γ)) =
      r.den ((γ, (flipS 𝔸).swap b) : (modelD16 𝔸).env (.sum .unit .unit :: Γ)) := by
  rw [flipSwap, CTmD16.den_subst, ModelD16.substEnv_cons, ModelD16.substEnv_wk, proof_val_flipNot]

theorem proof_agreeAt_flipNot (r : CTmD16 (thrD16 𝔸) (.sum .unit .unit :: Γ) k .reg)
    (P : CAssnD16 (thrD16 𝔸) Γ) :
    AgreeAtD16 (.op SEOpD16.flip .unit r) (.op SEOpD16.flip .unit (flipSwap r)) P := by
  refine fun γ q _ D hD _ => ?_
  have hret : FunSupports (↑D : Set 𝔸)
      (fun b : (modelD16 𝔸).sig.R (flipS 𝔸).ch => (Tree.ret b : (modelD16 𝔸).T _)) :=
    fun π _ b => Tree.smul_ret π b
  have e : Tree.bind (Tree.op (flipS 𝔸).ch)
      (fun b : (modelD16 𝔸).sig.R (flipS 𝔸).ch => (Tree.ret b : (modelD16 𝔸).T _)) =
      Tree.op (flipS 𝔸).ch := Tree.bind_ret _
  have key := (flipS 𝔸).agreeNom_swap hret q.1.1
  rw [e] at key
  refine ⟨(modelD16 𝔸).ty (.sum .unit .unit), inferInstance, Tree.op (flipS 𝔸).ch,
    Tree.bind (Tree.op (flipS 𝔸).ch) fun b => Tree.ret ((flipS 𝔸).swap b), (CTmD16.lam r).den γ,
    proof_den_flip' r γ, ?_, supports_flip D, (flipS 𝔸).supports_bind ((flipS 𝔸).funSupports_swap hret),
    funSupports_lamD16 r γ hD, fun _ _ => key⟩
  rw [proof_den_flip', Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  refine funext fun (b : (modelD16 𝔸).ty (.sum .unit .unit)) => ?_
  have e1 : (CTmD16.lam (flipSwap r)).den γ b =
      r.den ((γ, (flipS 𝔸).swap b) : (modelD16 𝔸).env (.sum .unit .unit :: Γ)) :=
    (den_lam_applyD16 (flipSwap r) γ b).trans (proof_den_flipSwap r γ b)
  have e2 : Tree.bind (Tree.thrF (Tree.ret ((flipS 𝔸).swap b))) ((CTmD16.lam r).den γ) =
      r.den ((γ, (flipS 𝔸).swap b) : (modelD16 𝔸).env (.sum .unit .unit :: Γ)) :=
    (congrArg (fun t => Tree.bind t ((CTmD16.lam r).den γ)) (Tree.thrF_ret _)).trans
      ((Tree.ret_bind _ _).trans (den_lam_applyD16 r γ _))
  exact e1.trans e2.symm

end Std

end SSA
