module

public import Silmaril.Logic.Lem.Recursion.Nominal.Count.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Targets.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Count

/-! # Binary tree traversal by two certified recursive calls -/

public section

namespace Silmaril.Logic.Lem.Recursion.Nominal.Count

open Core

variable {old : List TypeCtor} {I : TypeModel} (h : (family old).Realizes I) (δ : TyEnv 1)

theorem decreases : (group old).Decreases h.model (order h δ).rel :=
  Proofs.decreases h δ

/-- The new global is interpreted by well-founded execution at every
instantiation. The only old symbols belong to the realized family. -/
@[expose] def expansion : Model ((frag old).sum sig.fragment) :=
  (group old).extendWF h.model (order h) (decreases h)

theorem targets : Source.GroupTargets (group old) (expansion h) :=
  Source.groupTargets_iff.mpr ((group old).extendWF_valid h.model (order h) (decreases h))

@[expose] def compute : Val δ tree → Val δ result :=
  ((sig.function 0).map Hom.right).value (expansion h) δ

theorem equations : Equations h δ (compute h δ) :=
  Proofs.equations h δ _ ((group old).evalWF_solves h.model δ (order h δ).wf (decreases h δ))

theorem compute_eq (x : Val δ tree) (m : Val δ method) (plus : Nat → Nat → Nat) :
    compute h δ x m plus = h.fold Fin.elim0 δ (algebra δ m plus) root x :=
  Proofs.fold_eq h δ _ (equations h δ) x m plus

/-- The targets characterize the original constructor equations exactly
when the family operations retain their specified meanings. -/
theorem targets_iff (N : Model ((frag old).sum sig.fragment)) (ops : N.reduct Hom.left = h.model) :
    Source.GroupTargets (group old) N ↔ ∀ δ, Equations h δ (N _ (.inr (.fn 0)) δ) := by
  rw [Source.groupTargets_iff, Group.valid_iff, ops]
  exact ⟨fun e δ => Proofs.equations h δ _ (e δ), fun e δ => Proofs.solves h δ _ (e δ)⟩

theorem leaf_no_child (xs : Curried.Args δ ((family old).args Fin.elim0 root leaf))
    (y : Node (H := header old) (I := I) Fin.elim0 δ) :
    ¬ Child h Fin.elim0 δ y ⟨root, h.make Fin.elim0 δ root leaf xs⟩ := by
  erw [child_make h Fin.elim0 δ y root leaf xs]
  rintro ⟨_, hit⟩
  exact hit

end Silmaril.Logic.Lem.Recursion.Nominal.Count
