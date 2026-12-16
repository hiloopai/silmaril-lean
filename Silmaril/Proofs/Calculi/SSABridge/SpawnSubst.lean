module

public import Silmaril.Proofs.Calculi.SSABridge.SpawnCalls

public section

namespace Silmaril.Calculi.SSABridge.Spawn.Proofs

open SSA (Tree)
open SSA.Machine (Sched)
open Isotope (BoundCtx)
open Isotope.LetParIter
open Isotope.LetParIter.Institution (Expr)
open Isotope.Parallel (Derivation)
open Isotope.Semantics
open Parallel (Typed pack packTree carrier environment unpack tuple tupleTy)
open Parallel.Proofs (pack_pair pack_inl pack_inr pack_ret)

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W) {Γ : SSA.Ctx S} {A : S.Ty}

attribute [local instance] SSA.Machine.instNominalPUnit

set_option backward.isDefEq.respectTransparency false

variable {Δ : SSA.Ctx S} {L : S.LTy} {k : Nat}

theorem depth_subst (t : SSA.Ref.STm I Γ L) (σ : SSA.Subst Γ Δ) :
    depth I (subst I t σ) = depth I t := by
  induction t generalizing Δ <;> simp only [subst, depth, *]

theorem den_subst (t : SSA.Ref.STm I Γ L) (σ : SSA.Subst Γ Δ) (δ : I.env Δ) :
    (subst I t σ).den δ = t.den (I.substEnv σ δ) := by
  induction t generalizing Δ <;>
    simp only [subst, SSA.Ref.STm.den, SSA.Ref.RTm.den_subst, SSA.Ref.Model.val_subst,
      SSA.Ref.Model.substEnv_lift, *]
  case par =>
    apply congrArg
    funext p
    obtain ⟨x, y⟩ := p
    rw [I.substEnv_lift, I.substEnv_lift]

private theorem images_eval (σ : SSA.Subst Γ Δ) (δ : I.env Δ) (i : Fin Γ.length) :
    eval I (model I k) (images I k σ i).typing (environment I δ) =
      Sched.lift N (Tree.ret (environment I (I.substEnv σ δ) i)) := by
  induction Γ with
  | nil => exact Fin.elim0 i
  | cons B Γ ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact value_den I δ (σ .z)
    · exact ih (fun _ x => σ (.s x)) j

theorem run_substitute (σ : SSA.Subst Γ Δ) (a : Typed (signature I k) Γ A) (δ : I.env Δ) :
    run I (substitute I σ a) δ = run I a (I.substEnv σ δ) := by
  let _ := threadMonad I
  unfold run
  apply congrArg
  exact Parallel.Proofs.denote_bsubst I (model I k) I.sch.joinP (control I) _ a.typing
    (fun i => (images I k σ i).typing) _ _ (images_eval I σ δ)

end Silmaril.Calculi.SSABridge.Spawn.Proofs
