module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Model
public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Thms
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed

/-! # Read ordered validation as an equation of the existing MLIR institution -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed

open Silmaril.MLIR
open _root_.SSA.Indexed.MLIR.Regions (Presentation Packed)
open Traces (target treeObserves)

variable {O : Pure.OpSignature} (M : Model (Instr O)) {Γ R : Ctx} {k : Kind}

/-- Evaluation of the region slots agrees with lexical evaluation
for all three kinds of terminator, even inside a test or setup. -/
theorem run_quote (c : Block O Γ k) : run M (quote c) = eval M c :=
  Proofs.run_quote M c

variable (c d : Block O Γ (.yield R))

theorem observe_eq (x : Arith.Env Γ) (s : M.State) :
    (observe c).denote (model M) (fun _ => (x, s)) =
      {o | treeObserves (target M (lower c) (input M x) s) o} :=
  Proofs.observe_eq M c x s

/-- Satisfaction in the total, observation-valued model is equivalent
to agreement on every possible trace, including nonreturning ones. -/
theorem satisfaction :
    (equation c d).Holds (model M) ↔
      ∀ e s o, treeObserves (target M (lower c) e s) o ↔ treeObserves (target M (lower d) e s) o :=
  Proofs.satisfaction M c d

/-- Use any of the existing binary, indexed or mixed presentations.
Their pure SSA exit carries an observation set as a value. -/
theorem presented_iff (b : Presentation) :
    (b.room (signature O)).Sat ⟨Packed.pack (model M)⟩ (b.sentences _ (equation c d)) ↔
      ∀ e s o, treeObserves (target M (lower c) e s) o ↔ treeObserves (target M (lower d) e s) o := by
  rw [b.satisfaction, Packed.unpack_pack, satisfaction]

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed
