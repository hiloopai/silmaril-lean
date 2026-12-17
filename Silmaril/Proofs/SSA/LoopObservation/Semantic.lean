module

public import Silmaril.SSA.LoopObservation.Example.Defs
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolThr.Thms
import Silmaril.SSA.LoopRetraction.Thms
import Silmaril.Proofs.SSA.LoopObservation.Premises

/-! # The substituted loop still agrees with the source on SC runs -/

public section

namespace SSA.LoopRetraction.Observation.Example.Proofs

open Designated Designated.Ref Designated.SC Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

private theorem valid {l k : sigD16.LTy} {J : LTyR (thr A).parts [] l} {K : LTyR (thr A).parts [] k}
    {s : CTm (thr A) [] .nil l (.lab k)}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) Rules (.lab .tot J s K)) : CValidLab J s K :=
  (RunOrder.Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16
    specs_valid (eff_actValid A) id id (.forgetLab trivial d)).1

theorem semantic : CEqLab (RunOrder.SC.Std.poolEq A) (L A) (loop A) ((h A).ssubst (loop A)) (M A) := by
  have p := premisesRun (Sg := (specs A).lift) (Ax := ax A) true
  apply LoopRetraction.onRuns equivariantD16 noInventD16 Heap.w1 localActD16 p.pure p.names
    (valid p.exit) (valid p.body) (valid p.body) (valid p.enter) (valid p.project)
  · exact RunOrder.SC.Std.CEq.sound_std (j := .lab _ _ _ _) False.elim False.elim p.back
  · exact RunOrder.SC.Std.CEq.sound_std (j := .lab _ _ _ _) False.elim False.elim p.round

end SSA.LoopRetraction.Observation.Example.Proofs
