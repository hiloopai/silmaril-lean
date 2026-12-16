module

import Silmaril.SSA.ContextHoles.Thms

/-!
# A typed context with no thread-depth bound

New regression using Neel Krishnaswami's *ssa-v2* standard model.
Each round makes and destroys a lock protecting the empty resource.
The hole jumps back to the next round. The equation removes a stoup binding.
-/

namespace SSA.Std.ContextHolesChecks

open Ref Nom SepAlg
open scoped ProdAlg

noncomputable section
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

private abbrev U : sig.LTy := .arr .unit
private abbrev Γ (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : Ctx sig := [.base (thr 𝔸).lck, .unit]

private def emptyLock : FmlIn (thr 𝔸) [.unit] :=
  ⟨fun _ => ⟨.emp, 0⟩, fun _ _ => rfl, 0, fun _ => rfl⟩

private def entry : CAssn (thr 𝔸) [.unit] :=
  emptyLock.assn.star (Ref.obsA (thr 𝔸) _ ⊤ ∅)

private def exitTy : LTyR (thr 𝔸).parts [] U := .arr .unit entry Fx.one
private def holeTy : LTyR (thr 𝔸).parts (Γ 𝔸) (.prod U U) :=
  (LTyR.prod exitTy exitTy).wk.wk

private def cycleCtx : CCtx (thr 𝔸) (Γ 𝔸) (.prod U U) [] U .reg :=
  .app (.fixR .stoup (.lam (.newlock emptyLock (.destroy (.var .z) .hole)))) .unit

private def again : CTm (thr 𝔸) (Γ 𝔸) (.prod U U) .reg := .app (.snd .stoup) .unit

private theorem cycle_typed :
    CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (fun _ => True) holeTy entry.wk
      (.reg exitTy cycleCtx (entry.subst .unit)) := by
  have h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) (fun _ => True)
      (.lab .part exitTy .stoup exitTy) := .stoup trivial .part
  refine .app (.fixR (.eqEffectLab trivial .part h rfl (.reflLab trivial h) h)
    (.lam Fx.one ?_)) .unit
  exact .newlock (fun _ => thr_precise _) (.destroy .hole)

private theorem again_eq :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) (fun _ => True)
      (.eqReg false holeTy (.slet .stoup again) again entry.wk) := by
  have h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) (fun _ => True)
      (.reg .part holeTy again entry.wk Fx.one) :=
    .app trivial .part (.snd trivial .part (.stoup trivial .part)) .unit (Fx.le_refl Fx.one)
  exact .stoupBetaReg trivial (.sletReg trivial .part (.stoup trivial .part) h) h

private theorem initial :
    (((emp, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      ((entry (𝔸 := 𝔸)).subst .unit).sat PUnit.unit :=
  ⟨emp, (emp, Obs.obs ⊤ ∅), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, join_comm (join_emp _)⟩

private def cycleTree : (thr 𝔸).Tr ((model 𝔸).lab U) :=
  (cycleCtx.plug again).den PUnit.unit

private theorem covered : ContextHoles.Covers (holeTy (𝔸 := 𝔸)) entry.wk id
    (.reg exitTy cycleCtx (entry.subst .unit)) :=
  covers_std cycle_typed

private theorem same_out (w : Heap 𝔸) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget
      ((cycleCtx.plug (.slet .stoup again)).den PUnit.unit)))) w =
      (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget cycleTree))) w :=
  (CEq.out_closed_ctx_std_inner again_eq cycle_typed initial (join_comm (join_emp w))).1

section Unbounded

variable {S : ActSig.{0}} {F : Type}
private abbrev Tr (X : Type) := Tree (thrSigF 𝔸 F S).R X

private def step (B : F) (t : Tr (𝔸 := 𝔸) (F := F) (S := S) PUnit) :
    Tr (𝔸 := 𝔸) (F := F) (S := S) PUnit :=
  Tree.node ⟨.inr .newlock, B⟩ fun a => Tree.node ⟨.inr .destroy, a⟩ fun _ => t

private def round (B : F) (_ : PUnit) : Tr (𝔸 := 𝔸) (F := F) (S := S) (PUnit ⊕ PUnit) :=
  Tree.bind (Tree.thrOp .newlock B) fun a =>
    Tree.bind (Tree.thrOp .destroy a) fun _ => Tree.ret (.inr PUnit.unit)

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem unfold_round (B : F) :
    Tree.dagger (round (S := S) (𝔸 := 𝔸) B) PUnit.unit =
      step B (Tree.dagger (round B) PUnit.unit) := by
  conv_lhs => rw [Tree.dagger_fix]
  unfold step
  conv_lhs => arg 1; rw [round]
  erw [Tree.thrOp_bind .newlock, Tree.bind_node]
  congr 1
  funext a
  erw [Tree.thrOp_bind .destroy, Tree.bind_node]
  congr 1
  funext u
  exact Tree.ret_bind _ _

omit [DecidableEq 𝔸] in
private theorem unbounded {B : F} {t : Tr (𝔸 := 𝔸) (F := F) (S := S) PUnit}
    (h : t = step B t) (n : ℕ) : Tree.trunc n t ≠ t := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Tree.trunc_zero, h, step]
    exact Tree.bot_ne_node _ _
  | one =>
    erw [h, step, Tree.trunc_thr 0 .newlock B]
    intro he
    have e := congrFun (Tree.node_inj he) (Classical.arbitrary 𝔸)
    exact Tree.bot_ne_node _ _ e
  | more n ih _ =>
    erw [h, step, Tree.trunc_thr (n + 1) .newlock B]
    intro he
    have e := congrFun (Tree.node_inj he) (Classical.arbitrary 𝔸)
    erw [Tree.trunc_thr n .destroy (Classical.arbitrary 𝔸)] at e
    exact ih (congrFun (Tree.node_inj e) PUnit.unit)

end Unbounded

private theorem no_depth (n : ℕ) : Tree.trunc n (cycleTree (𝔸 := 𝔸)) ≠ cycleTree := by
  let B := (emptyLock (𝔸 := 𝔸)).at (PUnit.unit, PUnit.unit)
  have h : cycleTree (𝔸 := 𝔸) = Tree.dagger (round (S := (model 𝔸).sig) (𝔸 := 𝔸) B) PUnit.unit := by
    simp only [cycleTree, cycleCtx, again, CCtx.plug, CTm.den]
    rw [Tree.bind_ret]
    simp only [val_var_z]
    rfl
  rw [h]
  exact unbounded (unfold_round B) n

end
end SSA.Std.ContextHolesChecks
