module

public import Silmaril.SSA.BaseInsertion.Signature.Defs

/-!
# The two-total S4 test with exact built-in operations

Adapts Silmaril's `BaseInsertion.Total` test to a user instruction
in Neel Krishnaswami's *ssa-v2*, theory §1.6.
-/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Total

open Nom Ref SepAlg BaseStructure

variable (N : Type) [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- The resource to release. Keep the cell precisely on a match. -/
def release (l : Tm sig .pure Γ loc) (x y : Tm sig .pure Γ value) : Assn (model N) Γ :=
  ⟨fun γ => {w | if (model N).val x γ = (model N).val y γ then w = emp
    else w = Heap.single ((model N).val l γ) ((model N).val y γ)}, by
    intro π γ w h
    simp only [Set.mem_ofPred_eq, Model.val_smul, smul_left_cancel_iff] at *
    split at h <;> simp only [*, ite_true, ite_false, NomSepAlg.smul_emp, Heap.smul_single]
    rfl⟩

/-- Read the cell and release the indicated resource. -/
def compareCell (l : Tm sig .pure Γ loc) (x : Tm sig .pure Γ value) : RTm (model N) Γ finish .reg :=
  .op (.builtin .read) l (.exhale .unit (release N l.wk x.wk (.var .z)).wk (.app .stoup .unit))

/-- Compare the pointer with a newly stored zero. -/
def allocate (x : Tm sig .pure Γ value) : RTm (model N) Γ finish .reg :=
  .op .reserve (Tm.pop (S := sig) (Std.SPOp.num 0) .unit) (compareCell N (.var .z) x.wk)

/-- The private pointer and the second stored value differ on the real machine. -/
def trip : RTm (model N) [] finish .reg :=
  .slet (.lam (.app .stoup .unit)) (.slet (.lam (allocate N (.var .z))) (code N))

/-- A total alternative to the insertion that uses a blocking borrow. -/
def inserted : RTm (model N) [] finish (.lab finish) :=
  watch N (trip N)

end SSA.BaseInsertion.Signature.Total
