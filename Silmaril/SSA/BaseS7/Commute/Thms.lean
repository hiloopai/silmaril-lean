module

public import Silmaril.SSA.BaseS7.Commute.Defs
import Silmaril.Proofs.SSA.BaseS7.Commute.Model
import Silmaril.Proofs.SSA.BaseS7.Commute.Obstruction
import Silmaril.Proofs.SSA.BaseS7.Commute.Typing

/-! # Independence of the base commute typing premises

**Neel Krishnaswami**, *ssa-v2*, `notes/lab-assertions.md` §§4.1, 4.7, 6.1 (S7),
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
New Silmaril proof for general action specifications on the standard machine.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.BaseS7.Commute

open Nom Ref SSA.Std HeapTypicality BaseStructure
open Silmaril.SSA.MorphismCompleteness

variable {N : Type} [DecidableEq N] [Infinite N]

/-- All primitive contracts are valid in frames, with the original freshness flags. -/
theorem valid (f : SEOp) : ((contracts N).sp f).Valid ((contracts N).fresh f) :=
  Proofs.valid f

/-- Includes the heap and exchange schemas and all structural and effect rules. -/
theorem sound {H : EffAlg (model N)} {j : Judg (model N) H} (d : Der (system N) H j) : j.Valid :=
  Proofs.sound d

theorem inhabited_input (a : N) : Heap.single a (.num 0) ∈ (input N).sat ((), a) := by
  rw [input, mem_pt, val_numT]
  simp only [Model.val, Model.var]

/-- The two initial ghost instances of §4.7 fit on separate subheaps in either order. -/
theorem separate :
    let A := ((contracts N).sp SEOp.alloc).preAt (numT 0) .unit
    let C := ((contracts N).sp SEOp.ch).preAt .unit (.inl (.var .z))
    (input N).Entails ((A.star C).star .top) ∧ (input N).Entails ((C.star A).star .top) :=
  Proofs.separate

/-- Both are direct commute instances, including the swap of bound results. -/
theorem orientations :
    let R := CellRules.Rule (standard N) (Allocation.standardCells N) (contracts N) (input N)
    R (allocateFirst N) (chooseFirst N) ∧ R (chooseFirst N) (allocateFirst N) :=
  Proofs.orientations

/-- The second instruction uses the stronger instance made available by allocation. -/
theorem total : On (system N) (effects N) Regular (.reg .tot (finish N) (allocateFirst N) (input N) (actFx .ch)) :=
  Proofs.total (system N)

/-- Choice first cannot type at any grade, even with a different exit or effect algebra. -/
theorem no_typing {H : EffAlg (model N)} (μ : Mode) (L : LTyR (model N) [addr] (.arr .unit))
    (ε : H.E [addr]) : ¬ Der (system N) H (.reg μ L (chooseFirst N) (input N) ε) :=
  Proofs.no_typing (system N) μ L ε

/-- Changing just the equations cannot remove the obstruction. This also
covers keeping the standard empty equation table or imposing syntactic guards. -/
theorem any_equations (T : Specs (model N)) :
    let G := { contracts N with ax := T.ax }
    On G (effects N) Regular (.reg .tot (finish N) (allocateFirst N) (input N) (actFx .ch)) ∧
    ∀ (H : EffAlg (model N)) μ L ε, ¬ Der G H (.reg μ L (chooseFirst N) (input N) ε) :=
  ⟨Proofs.total T, fun _ => Proofs.no_typing T⟩

/-- In partial mode this decides §4.1's existential-grade question for both
orientations above. Total mode has the same obstruction. -/
theorem independent (μ : Mode) :
    Der (system N) (effects N) (.reg μ (finish N) (allocateFirst N) (input N) (actFx .ch)) ∧
    ¬ ∃ ε, Der (system N) (effects N) (.reg μ (finish N) (chooseFirst N) (input N) ε) := by
  refine ⟨?_, fun ⟨ε, h⟩ => no_typing μ _ ε h⟩
  cases μ with
  | part => exact .forgetReg (toDer total)
  | tot => exact toDer total

/-- Control case. The unchanged choice-first program is totally typable using
the original standard contracts. The negative result is signature dependent. -/
theorem original : Der (specs N) (effects N) (.reg .tot (finish N) (chooseFirst N) (input N) (actFx .ch)) :=
  Proofs.original

/-- The table admits exchange on two semantic partial triples. The resulting
equation and its validity still cannot supply the missing syntactic typing. -/
theorem equation : Der (system N) (effects N) (.eqReg (finish N) (allocateFirst N) (chooseFirst N) (input N)) :=
  Proofs.equation

theorem equal : EqReg (finish N) (allocateFirst N) (chooseFirst N) (input N) :=
  sound equation

end SSA.BaseS7.Commute
