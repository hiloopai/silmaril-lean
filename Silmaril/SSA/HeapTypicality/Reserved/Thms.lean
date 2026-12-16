module

public import Silmaril.SSA.HeapTypicality.Reserved.Defs
import Silmaril.Proofs.SSA.HeapTypicality.Reserved
import Silmaril.Proofs.SSA.HeapTypicality.ReservedActions
import Silmaril.Proofs.SSA.HeapTypicality.Coverage

/-!
# Fixed data with a different points-to interpretation

The counterexample satisfies the pinned sequential soundness hypotheses,
the heap specifications, and locality. The larger theory in the notes
also asks for specific region equations.
-/

public section

namespace SSA.HeapTypicality.Reserved

open Nom Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N]

theorem spec_valid (f : SEOp) : ((specs N).sp f).Valid ((specs N).fresh f) :=
  Proofs.spec_valid f

theorem equivariant : (implementation N).machine.Equivariant :=
  Proofs.equivariant

theorem noInvent : (implementation N).machine.NoInvent :=
  Proofs.noInvent

theorem enabled (a : (asig N).Act) (w : Heap N) : (implementation N).machine.step a w ≠ some ∅ :=
  Proofs.enabled a w

theorem readOnly : (implementation N).model.ReadOnly SEOp.read :=
  Proofs.readOnly

theorem deterministic (f : SEOp) (hf : f ≠ .ch) : (implementation N).model.Deterministic f :=
  Proofs.deterministic f hf

theorem localAct (a : (asig N).Act) : (implementation N).machine.LocalAct a :=
  Proofs.localAct a

/-- All the pinned sequential rules are sound with these specifications
and no additional region axioms. -/
theorem sound {e : EffAlg (implementation N).model} {j : Judg (implementation N).model e}
    (h : Der (specs N) e j) : j.Valid :=
  Der.sound (Sg := Reserved.specs N) Reserved.equivariant Reserved.noInvent Heap.w1 Std.w2 spec_valid
    (fun _ _ _ _ hx => hx.elim) h

variable {Γ : Ctx sig}

theorem covers (γ : (model ℕ).env Γ) (w : Heap ℕ) : w ∈ (covered false).sat γ :=
  Proofs.covers γ w

theorem uncovered (γ : (models true).model.env Γ) (l : ℕ) :
    Heap.single l (.num 0) ∉ (covered true).sat γ :=
  Proofs.uncovered γ l

/-- With precondition `x = 0 ∨ ¬ covered`, returning x and returning zero
agree in the standard model. They disagree on a reserved cell at x = 1. -/
theorem not_typical : ¬ language.Typical false :=
  Proofs.not_typical

end SSA.HeapTypicality.Reserved
