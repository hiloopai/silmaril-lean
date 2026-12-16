module

public import Silmaril.SSA.MorphismCompleteness.CellModels

import Silmaril.Proofs.SSA.MorphismCompleteness.CellInstances

/-!
# Two interpretations of the same sequential heap theory

Neel Krishnaswami's standard model and Silmaril's reserved-cell
countermodel. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.CellRules

open _root_.SSA Nom Ref Std HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N]

/-- The generalized contracts specialize without changing the port. -/
theorem standard_contracts :
    contracts (standard N) (Allocation.standardCells N) = specs N :=
  Proofs.standard_contracts

theorem reserved_contracts :
    contracts (Reserved.implementation N) (reserved N) = Reserved.specs N :=
  Proofs.reserved_contracts

/-- Standard membership, using the previously validated table. -/
theorem standard_lawful : Lawful (standard N) (Allocation.standardCells N) :=
  Proofs.standard_lawful

/-- All hypotheses hold simultaneously without altering any pure value or instruction. -/
theorem reserved_lawful : Lawful (Reserved.implementation N) (reserved N) :=
  Proofs.reserved_lawful

/-- The usual finite-map interpretation, including all the typed equations. -/
def ordinary (N : Type) [DecidableEq N] [Infinite N] : LocalHeap N :=
  ⟨standard N, Allocation.standardCells N, standard_lawful⟩

/-- Same values, names and maps. A physical zero fails to denote a logical cell. -/
def alternative (N : Type) [DecidableEq N] [Infinite N] : LocalHeap N :=
  ⟨Reserved.implementation N, reserved N, reserved_lawful⟩

namespace LocalHeap

variable (H : LocalHeap N)

/-- Equip the model with the full typed table in the sequential calculus. -/
def specs : Specs H.impl.model := table H.impl H.cells (contracts H.impl H.cells)

/-- Every derivation with the full table is sound, including substitutions
and frames in the port's signature rule. -/
theorem sound {E : EffAlg H.impl.model} {j : Judg H.impl.model E} (h : Der H.specs E j) : j.Valid :=
  Der.sound (Sg := H.specs) H.laws.equivariant H.laws.noInvent Heap.w1 Std.w2 H.laws.specified
    (fun _ _ _ _ e => H.laws.equations e.1 e.2.1 e.2.2) h

variable {Γ : Ctx sig} {k : sig.LTy} {P Q : Assn H.impl.model Γ} {f : SEOp}

/-- (I5) for every action, including free. -/
theorem havoc_past (hq : FixIgnores.Precise Q) (v : Tm sig .pure Γ (sig.esrc f))
    (e : Tm sig .pure Γ (H.specs.sp f).G) (h : P.Entails ((Q.star ((H.specs.sp f).preAt v e)).star .top))
    (r : RTm H.impl.model (sig.etrg f :: Γ) k .reg) :
    AgreeReg (RTm.havoc Q (.op f v (RTm.havoc Q.wk r))) (.op f v (RTm.havoc Q.wk r)) P :=
  ResourceLaws.past_op H.laws.equivariant H.laws.noInvent Heap.w1 Std.w2
    H.laws.localActions (H.laws.specified f) hq v e h r

/-- (I5) with a single havoc. Free is excluded. -/
theorem commute_havoc (hf : f ≠ .free) (hq : FixIgnores.Precise Q) (v : Tm sig .pure Γ (sig.esrc f))
    (e : Tm sig .pure Γ (H.specs.sp f).G) (h : P.Entails ((Q.star ((H.specs.sp f).preAt v e)).star .top))
    (r : RTm H.impl.model (sig.etrg f :: Γ) k .reg) :
    AgreeReg (RTm.havoc Q (.op f v r)) (.op f v (RTm.havoc Q.wk r)) P :=
  ResourceLaws.exchange_op H.laws.equivariant H.laws.noInvent Heap.w1 H.laws.localActions
    (H.laws.specified f) hq v e (fun _ => H.laws.fit f _ hf) h r

end LocalHeap
end Silmaril.SSA.MorphismCompleteness.CellRules
