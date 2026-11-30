module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Defs
public import Silmaril.SSA.Isotope.LetParIter.Substitution.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Isotope.LetParIter
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n k : Nat}
  {β : BoundCtx SCType n} {δ : BoundCtx SCType k} {t : LetParIter.Tm ν Instr n} {A : SCType}

private theorem lower_bv_cast (i : Fin k) (h : δ.get i = A) (γ : CtxDen Γ) (ρ : BoundDen δ) :
    lower (h ▸ (Parallel.Derivation.bv (Φ := Instr) (Γ := Γ) (β := δ) (i := i))) γ ρ =
      Lowered.returning (h ▸ BoundDen.get ρ i) := by
  cases h
  rw [lower]

private def iterate {C D : SCType} (seed : Lowered (value C))
    (body : value C → Lowered (value (coprod D C))) : Lowered (value D) :=
  ⟨_, .inl seed.entry,
    seed.machine.iterateMachines (fun a => (body a).machine) (fun a => (body a).entry)⟩

private def parallel {C D : Type} (left : Lowered C) (right : Lowered D) : Lowered (C × D) :=
  ⟨_, (left.entry, right.entry), left.machine.parallel right.machine⟩

set_option backward.isDefEq.respectTransparency false in
theorem lower_rename (d : Parallel.Derivation Instr Γ β t A) (r : BoundCtx.Renaming β δ)
    (γ : CtxDen Γ) (ρ : BoundDen δ) :
    lower (Typing.rename r d) γ ρ = lower d γ (pullBound r ρ) := by
  induction d generalizing k δ with
  | fv | unit => simp only [Typing.rename, lower]
  | bv =>
      simp only [Typing.rename, lower, get_pullBound]
      exact lower_bv_cast _ _ γ ρ
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
      simp only [Typing.rename, lower, ih]
  | let₁ _ _ iha ihb | let₂ _ _ iha ihb =>
      simp only [Typing.rename, lower, iha, ihb, pullBound_up]
  | pair _ _ iha ihb =>
      simp only [Typing.rename, lower, iha, ihb]
  | case _ _ _ ihe ihl ihr =>
      simp only [Typing.rename, lower, ihe, ihl, ihr, pullBound_up]
  | iter da db iha ihb =>
      simp only [Typing.rename]
      exact congrArg₂ (iterate (C := _) (D := _)) (iha r ρ) (funext fun a =>
        (ihb (r.up _) (ρ, a)).trans (congrArg (lower db γ) (pullBound_up r ρ _ a)))
  | par da db iha ihb =>
      simp only [Typing.rename]
      exact congrArg₂ parallel (iha r ρ) (ihb r ρ)

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport
