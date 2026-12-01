module

public import Silmaril.X86.Assembly.Block.Defs

/-!
# Structural soundness theorems for validated assembly blocks

## What is proved here

Five unconditional structural theorems about any `AssemblyBlock`:

1. `preserved_disjoint_clobbers` — `r ∈ preserved → r ∉ actualClobbers`.
2. `actual_subset_may` — `r ∈ actualClobbers → r ∈ mayClobber`.
3. `sysvFunction_has_ret` — a `sysvFunction` block's instruction list contains `ret`.
4. `fragment_no_ret` — a `fragment` block's instruction list does not contain `ret`.
5. `sysv_calleeSaved_not_clobbered` — no SysV callee-saved register in `actualClobbers`.

Each proof follows the same pattern:
1. Assume the structural property fails (by_contra / case split on the Bool result).
2. Show that the specific `ValidationError` is a member of one of the ten per-check
   helper functions that compose `checkAnnotations`.
3. Use a `Subset` chain (the `checkXxx_subset` lemmas) to lift membership to
   membership in the full `checkAnnotations` result.
4. Use `List.ne_nil_of_mem` + `b.valid : checkAnnotations ... = []` for the
   contradiction.

## What is NOT proved here

* Semantic correctness: that the machine writes exactly the declared registers.
  Input and output `VarBinding`s are **declarations**, not liveness proofs.
  Liveness / definite-assignment proofs require a data-flow analysis.
* The semantics of `ret` (RSP write, return-slot read): see `PureLeaf.Correct`.
* Full SysV ABI conformance: see `AbiFunction.SysV`.

For end-to-end semantic proofs on concrete blocks, see `Examples.lean`.
-/

@[expose] public section

namespace Silmaril.X86.Assembly.Block

open Silmaril.X86 (Reg sysv64)

/-! ### Subset lemmas for the `++` chain in `checkAnnotations`

`checkAnnotations` = C1 ++ C2 ++ C3 ++ C4 ++ C5 ++ C6 ++ C7 ++ C8 ++ C9 ++ C10

Left-associative: `(((((((((C1 ++ C2) ++ C3) ++ C4) ++ C5) ++ C6) ++ C7) ++ C8) ++ C9) ++ C10)`.

Each lemma proves that one component is a subset of the full result.
Used to lift element-level membership to `checkAnnotations` membership. -/

private lemma checkActualMay_subset
    (instrs : List Ext.Instr) (kind : BlockKind) (vars : VarMap) (cl : ClobberDecl) :
    checkActualMay cl ⊆ checkAnnotations instrs kind vars cl := by
  simp only [checkAnnotations]
  -- C4 ⊆ L4 by subset_append_right; L4 ⊆ L5 ⊆ ... ⊆ L10 by subset_append_left × 6
  exact List.Subset.trans (List.subset_append_right _ _)
    (List.Subset.trans (List.subset_append_left _ _)
      (List.Subset.trans (List.subset_append_left _ _)
        (List.Subset.trans (List.subset_append_left _ _)
          (List.Subset.trans (List.subset_append_left _ _)
            (List.Subset.trans (List.subset_append_left _ _)
              (List.subset_append_left _ _))))))

private lemma checkPreservedConflict_subset
    (instrs : List Ext.Instr) (kind : BlockKind) (vars : VarMap) (cl : ClobberDecl) :
    checkPreservedConflict cl ⊆ checkAnnotations instrs kind vars cl := by
  simp only [checkAnnotations]
  -- C5 ⊆ L5 by subset_append_right; L5 ⊆ L6 ⊆ ... ⊆ L10 by subset_append_left × 5
  exact List.Subset.trans (List.subset_append_right _ _)
    (List.Subset.trans (List.subset_append_left _ _)
      (List.Subset.trans (List.subset_append_left _ _)
        (List.Subset.trans (List.subset_append_left _ _)
          (List.Subset.trans (List.subset_append_left _ _)
            (List.subset_append_left _ _)))))

private lemma checkKindRet_subset
    (instrs : List Ext.Instr) (kind : BlockKind) (vars : VarMap) (cl : ClobberDecl) :
    checkKindRet kind instrs ⊆ checkAnnotations instrs kind vars cl := by
  simp only [checkAnnotations]
  -- C9 ⊆ L9 by subset_append_right; L9 ⊆ L10 by subset_append_left × 1
  exact List.Subset.trans (List.subset_append_right _ _) (List.subset_append_left _ _)

private lemma checkCalleeSaved_subset
    (instrs : List Ext.Instr) (kind : BlockKind) (vars : VarMap) (cl : ClobberDecl) :
    checkCalleeSaved kind cl ⊆ checkAnnotations instrs kind vars cl := by
  simp only [checkAnnotations]
  -- C10 ⊆ L10 by subset_append_right
  exact List.subset_append_right _ _

/-! ### Structural soundness theorems -/

/-- A validated block's `preserved` and `actualClobbers` are disjoint.

Proof: if `r ∈ preserved ∩ actualClobbers`, then `checkPreservedConflict` emits
`preservedClobberConflict r`, making `checkAnnotations` non-empty.  Contradicts
`b.valid`. -/
theorem preserved_disjoint_clobbers {source : String} (b : AssemblyBlock source)
    (r : Reg) (hr : b.clobbers.preserved.contains r = true) :
    b.clobbers.actualClobbers.contains r = false := by
  cases hac : b.clobbers.actualClobbers.contains r with
  | false => rfl
  | true =>
    exfalso
    apply absurd b.valid
    apply List.ne_nil_of_mem (a := ValidationError.preservedClobberConflict r)
    apply checkPreservedConflict_subset b.instructions b.kind b.vars b.clobbers
    simp only [checkPreservedConflict, List.mem_map]
    exact ⟨r, List.mem_filter.mpr ⟨List.contains_iff_mem.mp hr, hac⟩, rfl⟩

/-- A validated block's `actualClobbers ⊆ mayClobber`.

Proof: if `r ∈ actualClobbers` and `r ∉ mayClobber`, then `checkActualMay` emits
`actualNotSubsetOfMay r`. -/
theorem actual_subset_may {source : String} (b : AssemblyBlock source)
    (r : Reg) (hac : b.clobbers.actualClobbers.contains r = true) :
    b.clobbers.mayClobber.contains r = true := by
  cases hm : b.clobbers.mayClobber.contains r with
  | true => rfl
  | false =>
    exfalso
    apply absurd b.valid
    apply List.ne_nil_of_mem (a := ValidationError.actualNotSubsetOfMay r)
    apply checkActualMay_subset b.instructions b.kind b.vars b.clobbers
    simp only [checkActualMay, List.mem_map]
    exact ⟨r, List.mem_filter.mpr ⟨List.contains_iff_mem.mp hac, by simp only [hm, Bool.not_false]⟩, rfl⟩

/-- A validated `sysvFunction` block's instruction list contains `ret`. -/
theorem sysvFunction_has_ret {source : String} (b : AssemblyBlock source)
    (hk : b.kind = .sysvFunction) : b.instructions.contains Ext.Instr.ret = true := by
  cases h : b.instructions.contains Ext.Instr.ret with
  | true => rfl
  | false =>
    exfalso
    apply absurd b.valid
    apply List.ne_nil_of_mem (a := ValidationError.sysvFunctionMissingRet)
    apply checkKindRet_subset b.instructions b.kind b.vars b.clobbers
    simp only [checkKindRet, hk, h, Bool.not_false, ite_true, List.mem_singleton]

/-- A validated `fragment` block's instruction list does not contain `ret`. -/
theorem fragment_no_ret {source : String} (b : AssemblyBlock source)
    (hk : b.kind = .fragment) : b.instructions.contains Ext.Instr.ret = false := by
  cases h : b.instructions.contains Ext.Instr.ret with
  | false => rfl
  | true =>
    exfalso
    apply absurd b.valid
    apply List.ne_nil_of_mem (a := ValidationError.fragmentContainsRet)
    apply checkKindRet_subset b.instructions b.kind b.vars b.clobbers
    simp only [checkKindRet, hk, h, ite_true, List.mem_singleton]

/-- A validated SysV function block does not declare any callee-saved register
as an actual clobber. -/
theorem sysv_calleeSaved_not_clobbered {source : String} (b : AssemblyBlock source)
    (hk : b.kind = .sysvFunction)
    (r : Reg) (hr : sysv64.calleeSaved.contains r = true) :
    b.clobbers.actualClobbers.contains r = false := by
  cases hac : b.clobbers.actualClobbers.contains r with
  | false => rfl
  | true =>
    exfalso
    apply absurd b.valid
    apply List.ne_nil_of_mem (a := ValidationError.sysvCalleeSavedClobbered r)
    apply checkCalleeSaved_subset b.instructions b.kind b.vars b.clobbers
    simp only [checkCalleeSaved, hk, List.mem_map]
    exact ⟨r, List.mem_filter.mpr ⟨List.contains_iff_mem.mp hr, hac⟩, rfl⟩

end Silmaril.X86.Assembly.Block
