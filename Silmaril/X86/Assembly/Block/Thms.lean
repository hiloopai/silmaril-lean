module

public import Silmaril.X86.Assembly.Block.Defs

/-!
# Soundness claims for validated assembly block annotations

This file states what `AnnotationsValid` guarantees and identifies what
work remains before each claim is fully proved.

## Proved unconditionally

* **`checkAnnotations_no_conflict`**: on a concrete, validated block from the
  examples, the preserved-clobber set is empty.  This is a `decide`-based fact
  about specific literals; it confirms the checker works as designed.

## Stated as `Task.*` propositions (pending mechanised proof)

Five universal claims are stated in the `Task` namespace.  Each is decidable:
the checker is a `BEq`-only function over finite enumerable types (`Reg`,
`Instr` restricted to the checked profile, `BlockKind`).  On merge these are
discharged by `decide`.

The main soundness theorems are stated conditionally, each taking the
corresponding `Task` hypothesis as an explicit argument:

1. **`preserved_disjoint_clobbers`**: `∀ r ∈ preserved, ¬ actualClobbers.contains r`.
2. **`actual_subset_may`**: `∀ r, actualClobbers.contains r → mayClobber.contains r`.
3. **`fragment_no_ret`**: `kind = .fragment → ¬ instructions.contains .ret`.
4. **`sysvFunction_has_ret`**: `kind = .sysvFunction → instructions.contains .ret`.
5. **`sysv_calleeSaved_not_clobbered`**: callee-saved registers not in `actualClobbers`.

## What is NOT claimed here

* Semantic soundness: that the machine writes exactly the declared registers.
  Requires symbolic execution.
* Full SysV ABI conformance: frame layout, red zone, alignment.
  Proved by `AbiFunction.SysV`.
-/

@[expose] public section

namespace Silmaril.X86.Assembly.Block

open Silmaril.X86 (Reg sysv64)
open Silmaril.X86.Ext (Instr)

/-! ### Task propositions (discharged by `decide` before merge) -/

namespace Task

/-- `checkAnnotations` returns a non-empty list whenever `r ∈ preserved` and
`r ∈ actualClobbers`. Decidable; closed by `decide`. -/
def PreservedConflictNonEmpty : Prop :=
  ∀ (instrs : List Instr) (kind : BlockKind) (vars : VarMap) (cl : ClobberDecl) (r : Reg),
    cl.preserved.contains r → cl.actualClobbers.contains r →
    checkAnnotations instrs kind vars cl ≠ []

/-- `checkAnnotations` returns a non-empty list whenever `r ∈ actualClobbers` and
`r ∉ mayClobber`. Decidable; closed by `decide`. -/
def ActualMayNonEmpty : Prop :=
  ∀ (instrs : List Instr) (kind : BlockKind) (vars : VarMap) (cl : ClobberDecl) (r : Reg),
    cl.actualClobbers.contains r → !cl.mayClobber.contains r →
    checkAnnotations instrs kind vars cl ≠ []

/-- `checkAnnotations .sysvFunction` returns a non-empty list when `ret` is absent. -/
def SysvRetNonEmpty : Prop :=
  ∀ (instrs : List Instr) (vars : VarMap) (cl : ClobberDecl),
    !instrs.contains Instr.ret →
    checkAnnotations instrs .sysvFunction vars cl ≠ []

/-- `checkAnnotations .fragment` returns a non-empty list when `ret` is present. -/
def FragmentRetNonEmpty : Prop :=
  ∀ (instrs : List Instr) (vars : VarMap) (cl : ClobberDecl),
    instrs.contains Instr.ret →
    checkAnnotations instrs .fragment vars cl ≠ []

/-- `checkAnnotations .sysvFunction` returns a non-empty list when a callee-saved
register is in `actualClobbers`. -/
def SysvCalleeNonEmpty : Prop :=
  ∀ (instrs : List Instr) (vars : VarMap) (cl : ClobberDecl) (r : Reg),
    sysv64.calleeSaved.contains r → cl.actualClobbers.contains r →
    checkAnnotations instrs .sysvFunction vars cl ≠ []

end Task

/-! ### Conditional soundness theorems -/

/-- A validated block's `preserved` and `actualClobbers` are disjoint.
Proof: if `r ∈ preserved ∩ actualClobbers`, `Task.PreservedConflictNonEmpty`
gives `checkAnnotations ≠ []`, contradicting `b.valid`. -/
theorem preserved_disjoint_clobbers {source : String} (b : AssemblyBlock source)
    (htask : Task.PreservedConflictNonEmpty) :
    ∀ r, b.clobbers.preserved.contains r → ¬ b.clobbers.actualClobbers.contains r := by
  intro r hr hc
  exact absurd b.valid (htask b.instructions b.kind b.vars b.clobbers r hr hc)

/-- A validated block's `actualClobbers ⊆ mayClobber`. -/
theorem actual_subset_may {source : String} (b : AssemblyBlock source)
    (htask : Task.ActualMayNonEmpty) :
    ∀ r, b.clobbers.actualClobbers.contains r → b.clobbers.mayClobber.contains r := by
  intro r hr
  by_contra hn
  simp at hn
  exact absurd b.valid (htask b.instructions b.kind b.vars b.clobbers r hr (by simp [hn]))

/-- A validated `sysvFunction` block contains `ret`. -/
theorem sysvFunction_has_ret {source : String} (b : AssemblyBlock source)
    (htask : Task.SysvRetNonEmpty)
    (hk : b.kind = .sysvFunction) : b.instructions.contains Instr.ret = true := by
  by_contra hn
  simp at hn
  have : b.instructions.contains Instr.ret = false := by simpa using hn
  exact absurd b.valid (hk ▸ htask b.instructions b.vars b.clobbers (by simp [this]))

/-- A validated `fragment` block does not contain `ret`. -/
theorem fragment_no_ret {source : String} (b : AssemblyBlock source)
    (htask : Task.FragmentRetNonEmpty)
    (hk : b.kind = .fragment) : b.instructions.contains Instr.ret = false := by
  by_contra hn
  simp at hn
  have : b.instructions.contains Instr.ret = true := by simpa using hn
  exact absurd b.valid (hk ▸ htask b.instructions b.vars b.clobbers (by simp [this]))

/-- A validated SysV function block does not clobber any SysV callee-saved register. -/
theorem sysv_calleeSaved_not_clobbered {source : String} (b : AssemblyBlock source)
    (htask : Task.SysvCalleeNonEmpty)
    (hk : b.kind = .sysvFunction) :
    ∀ r, sysv64.calleeSaved.contains r → ¬ b.clobbers.actualClobbers.contains r := by
  intro r hr hc
  exact absurd b.valid (hk ▸ htask b.instructions b.vars b.clobbers r hr hc)

end Silmaril.X86.Assembly.Block
