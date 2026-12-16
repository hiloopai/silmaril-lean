module

public import Silmaril.SSA.BaseStructure.Standard.Thms

/-!
# Inserting a label under a location binder

New examples for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-theory.md` §1.6.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-v2/comparisons/base-insertion.md`.
-/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion

open Nom Ref SepAlg SSA.Std BaseStructure

abbrev loc : sig.Ty := .base .loc
abbrev value : sig.Ty := .base .val
abbrev finish : sig.LTy := .arr .unit

variable (N : Type) [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- The empty heap or a single cell containing zero. -/
def small : Assn (model N) Γ :=
  ⟨fun _ => {w | w = emp ∨ ∃ a, w = Heap.single a (.num 0)},
    by rintro π _ _ (rfl | ⟨a, rfl⟩)
       · exact .inl (NomSepAlg.smul_emp π)
       · exact .inr ⟨π • a, Heap.smul_single ..⟩⟩

/-- Both the entry and the exit accept exactly the small heaps. -/
def boundary : LTyR (model N) Γ finish := .arr .unit (small N) .one

/-- Only a pointer names a cell. Its address determines the entire resource. -/
def pointed (v : Tm sig .pure Γ value) : Assn (model N) Γ :=
  ⟨fun γ => {w | ∃ a, (model N).val v γ = Val.name a ∧ w = Heap.single a (.num 0)},
    by rintro π γ w ⟨a, ha, rfl⟩
       exact ⟨π • a, (model N).val_smul π v γ |>.trans (congrArg (π • ·) ha), Heap.smul_single ..⟩⟩

/-- Borrow the named cell and immediately release it. A conflicting frame can block the inhale. -/
def borrow (v : Tm sig .pure Γ value) : RTm (model N) Γ finish .reg :=
  .inhale .unit (pointed N v).wk (.exhale .unit (pointed N v).wk.wk (.app .stoup .unit))

/-- Produce a private pointer via the imprecise allocation contract, then use it. -/
def trip : RTm (model N) [] finish .reg :=
  .slet (.lam (borrow N (.var .z))) (Weakening.forward (Weakening.code N))

/-- The unit observation is functional. Its typing premise ranges over all heaps. -/
def watch (q : RTm (model N) [] finish .reg) : RTm (model N) [] finish (.lab finish) :=
  .lam (.observe .unit .top q.wk.wk)

/-- An insertion using the potentially blocking borrow. -/
def inserted : RTm (model N) [] finish (.lab finish) := watch N (trip N)

/-- A location binder followed by a call. No invariant is used to type this label. -/
def entry : RTm (model N) [] finish (.lab (.arr loc)) := .lam (.app .stoup .unit)

/-- The region may acquire a zero cell, or nothing, before the call. -/
def receiver : RTm (model N) [] finish .reg := .inhale loc (small N) (.app .stoup .unit)

end SSA.BaseInsertion

namespace SSA.BaseInsertion.Total

open Nom Ref SepAlg SSA.Std BaseStructure Weakening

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
  .op .read l (.exhale .unit (release N l.wk x.wk (.var .z)).wk (.app .stoup .unit))

/-- Compare the pointer with a newly stored zero. -/
def allocate (x : Tm sig .pure Γ value) : RTm (model N) Γ finish .reg :=
  .op .alloc (.pop (SPOp.num 0) .unit) (compareCell N (.var .z) x.wk)

/-- The private pointer and the second stored value differ on the real machine. -/
def trip : RTm (model N) [] finish .reg :=
  .slet (.lam (.app .stoup .unit)) (.slet (.lam (allocate N (.var .z))) (forward (code N)))

/-- A total alternative to the insertion that uses a blocking borrow. -/
def inserted : RTm (model N) [] finish (.lab finish) :=
  watch N (trip N)

end SSA.BaseInsertion.Total
