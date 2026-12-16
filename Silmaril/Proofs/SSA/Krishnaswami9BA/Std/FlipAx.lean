module

public import Silmaril.SSA.Krishnaswami9BA.Std.FlipAx.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/FlipAx.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}

theorem proof_agreeAt_flipNot9BA (r : CTm9BA (thrD16 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg)
    (P : CAssnD16 (thrD16 𝔸) Γ) :
    AgreeAt9BA (.op SEOpD16.flip .unit r) (.op SEOpD16.flip .unit (flipSwap9BA r)) P := by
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
    Tree.bind (Tree.op (flipS 𝔸).ch) fun b => Tree.ret ((flipS 𝔸).swap b), (CTm9BA.lam r).den γ,
    den_flip'9BA r γ, ?_, supports_flip D, (flipS 𝔸).supports_bind ((flipS 𝔸).funSupports_swap hret),
    funSupports_lam9BA r γ hD, fun _ _ => key⟩
  rw [den_flip'9BA, Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  refine funext fun (b : (modelD16 𝔸).ty (.sum .unit .unit)) => ?_
  have e1 : (CTm9BA.lam (flipSwap9BA r)).den γ b =
      r.den ((γ, (flipS 𝔸).swap b) : (modelD16 𝔸).env (.sum .unit .unit :: Γ)) :=
    (den_lam_apply9BA (flipSwap9BA r) γ b).trans (den_flipSwap9BA r γ b)
  have e2 : Tree.bind (Tree.thrF (Tree.ret ((flipS 𝔸).swap b))) ((CTm9BA.lam r).den γ) =
      r.den ((γ, (flipS 𝔸).swap b) : (modelD16 𝔸).env (.sum .unit .unit :: Γ)) :=
    (congrArg (fun t => Tree.bind t ((CTm9BA.lam r).den γ)) (Tree.thrF_ret _)).trans
      ((Tree.ret_bind _ _).trans (den_lam_apply9BA r γ _))
  exact e1.trans e2.symm

end Std

end SSA
