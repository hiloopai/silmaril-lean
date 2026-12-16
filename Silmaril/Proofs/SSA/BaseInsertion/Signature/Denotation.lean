module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Interpret
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Scheduler

/-! # Identifying implementations commutes with denotation -/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref ImplementationMaps

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : sig.LTy} {X : sig.CTy}

private abbrev lowered : (X : sig.CTy) → Sem (model N) k X → Sem (Std.model N) k X
  | .reg, c => expand implement c
  | .lab _, t => fun a => expand implement (t a)

private theorem act (f : Op) (a : (model N).ty (sig.esrc f)) :
    expand implement ((model N).act f a) = (Std.model N).act f.impl a :=
  expand_op _ _

private theorem inhale (A : sig.Ty) (Q : Fam N ((model N).ty A) (Heap N)) :
    expand implement ((model N).inhale A Q) = (Std.model N).inhale A Q := expand_op _ _

private theorem exhale (A : sig.Ty) (Q : Fam N ((model N).ty A) (Heap N)) :
    expand implement ((model N).exhale A Q) = (Std.model N).exhale A Q := expand_op _ _

private theorem observe (A : sig.Ty) (Q : Fam N ((model N).ty A) (Heap N)) :
    expand implement ((model N).observe A Q) = (Std.model N).observe A Q := expand_op _ _

private theorem new : expand implement (model N).new = (Std.model N).new := expand_op _ _

private theorem den_lower (t : RTm (model N) Γ k X) (γ : (model N).env Γ) :
    (lower t).den γ = lowered X (t.den γ) := by
  induction t
  case slet _ _ _ X t u ht hu =>
    cases X <;> simp only [lower, RTm.den, ht, hu, lowered, expand_bind]
  case abort v => exact ((model N).val v γ).elim
  all_goals simp_all only [lower, RTm.den, lowered, val_lower, expand_ret, expand_bind, expand_dagger]
  case op => rw [act]
  case inhale => rw [inhale]; rfl
  case exhale => rw [exhale]; rfl
  case observe => rw [observe]; rfl
  case new => rw [new]; rfl
  case par => rw [expand_inter]
  all_goals first | (funext x; cases x <;> rfl) | (split <;> rfl)

theorem lower_out (r : RTm (model N) Γ k .reg) (γ : (model N).env Γ) :
    Preserves (Std.model N).M (model N).M (r.den γ) ((lower r).den γ) := by
  rw [den_lower]
  exact project_out (r.supports_den γ)

end SSA.BaseInsertion.Signature.Proofs
