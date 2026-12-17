module

public import Silmaril.SSA.KrishnaswamiForkRuns.Std.FlipAx.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/FlipAx.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std _root_.SSA.V4b3f8f5b.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}

theorem proof_agreeAtRuns_flipNot (r : CTm (thr 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg)
    (P : CAssn (thr 𝔸) Γ) :
    SSA.SC.AgreeAtRuns (.op SSA.Std.SEOpD16.flip .unit r) (.op SSA.Std.SEOpD16.flip .unit (flipSwap r)) P := by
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
    den_flip' r γ, ?_, supports_flip D, (flipS 𝔸).supports_bind ((flipS 𝔸).funSupports_swap hret),
    funSupports_lam r γ hD, fun _ _ => key⟩
  rw [den_flip', Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  refine funext fun (b : (model 𝔸).ty (.sum .unit .unit)) => ?_
  have e1 : (CTm.lam (flipSwap r)).den γ b =
      r.den ((γ, (flipS 𝔸).swap b) : (model 𝔸).env (.sum .unit .unit :: Γ)) :=
    (den_lam_apply (flipSwap r) γ b).trans (den_flipSwap r γ b)
  have e2 : Tree.bind (Tree.thrF (Tree.ret ((flipS 𝔸).swap b))) ((CTm.lam r).den γ) =
      r.den ((γ, (flipS 𝔸).swap b) : (model 𝔸).env (.sum .unit .unit :: Γ)) :=
    (congrArg (fun t => Tree.bind t ((CTm.lam r).den γ)) (Tree.thrF_ret _)).trans
      ((Tree.ret_bind _ _).trans (den_lam_apply r γ _))
  exact e1.trans e2.symm

end SSA.V4b3f8f5b.SC.Std
