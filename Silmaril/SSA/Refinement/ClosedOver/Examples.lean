module

public import Silmaril.SSA.Refinement.ClosedOver.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Std.ValidNotSafe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Ghost.Thms
import Silmaril.Proofs.SSA.Refinement.ClosedOver.Example

/-!
# Neel Krishnaswami's N5 on the standard RA scheduler

The child takes the singleton, stops and is joined. The parent then reads.
The annotation allows any value to come back. The run returns the cell containing zero.
-/

public section

namespace SSA.Refinement.ClosedOver

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

local notation "R" => RAV.overT A

/-- Partial correctness in every RA frame, with the precise post that
Krishnaswami's `Std.n5_not_safeD` shows the annotated SC judgment cannot establish. -/
theorem n5_triple (l : A) :
    (R).PoolTripleV (St.init (Tree.forget (Std.n5 l)))
      ((R).upPre {Heap.single l (.num 0)}) (plusR ((R).upQ (Std.n5Post l) ∅)) := by
  apply poolTripleV (sem := (Std.thrD16 A).sem) (Q := Std.n5Post l ∅)
  rintro _ rfl
  exact ⟨{l}, Std.n5_validRuns (Finset.mem_singleton_self l)⟩

/-- An actual exiting run, avoiding any finite reserve, from any current
history of the zero singleton. The main view is current on the returned cell. -/
theorem n5_exits (l : A) (V : RA.View A) (m : RAV.Mem A)
    (he : (R).erase m = Heap.single l (.num 0)) (hc : (R).Cur V m) (F : Finset A) :
    ∃ B V' m' pm, RPoolExitsV (R).MR (St.init (Tree.forget (Std.n5 l)), Views.init V) m
      B .unit V' m' ∧ Disjoint B F ∧ V ≤ V' ∧ Sub pm m' ∧ (R).Cur V' pm ∧
        (R).erase pm = Heap.single l (.num 0) :=
  Proofs.n5_exits l V m he hc F

/-- A concrete input to the existential result, using the standard history lift. -/
theorem n5_lift (l : A) (F : Finset A) :
    let h := Heap.single l (.num 0)
    ∃ B V' m' pm, RPoolExitsV (R).MR (St.init (Tree.forget (Std.n5 l)), Views.init ((R).vlift h))
      ((R).lift h) B .unit V' m' ∧ Disjoint B F ∧ (R).vlift h ≤ V' ∧
      Sub pm m' ∧ (R).Cur V' pm ∧ (R).erase pm = h :=
  n5_exits l _ _ ((R).erase_lift _) ((R).cur_lift _) F

/-- Removing initial currency admits an immediate RA fault on an SC-valid singleton read. -/
theorem stale_read (l : A) :
    ValidRuns (Std.modelD16 A).Mt (Std.thrD16 A).sem (Std.n5Post l) (fun _ => ∅)
      {l} (Std.readRet l) (Std.statePart (Heap.single l (.num 0))) ∧
    RPoolFault (R).MR (St.init (Tree.forget (Std.readRet l)), Views.init .zero)
      (RAV.ofHeap (Heap.single l (.num 0))) :=
  Proofs.stale_read l

end SSA.Refinement.ClosedOver
