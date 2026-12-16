module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Closure
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Layout
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Cycle
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Compiler

/-! # Ordered translation validation for capturing SCF regions -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures

open Silmaril.MLIR
open _root_.SSA (Tree)
open Traces (Observation source target treeObserves observes start)

variable {O : Pure.OpSignature} (M : Model (Instr O)) {I J R : List Arith.Width}

theorem unpack_pack (x : Arith.Env I) : unpack M I (pack M x) = x :=
  Proofs.unpack_pack M x

theorem pack_unpack (x : Data M (row I)) : pack M (unpack M I x) = x :=
  Proofs.pack_unpack M x

/-- Every compiled input represents a native environment. -/
theorem input_surjective : Function.Surjective (input M (Γ := I)) := by
  rintro ⟨v, _⟩
  exact ⟨unpack M I v, Prod.ext (pack_unpack M v) rfl⟩

/-- The closure carries exactly the same lexical suffix on both exits
and backedges. The payload and the store can change independently. -/
theorem round_eq (l : SCF.IfWhile.LoopArm O I J) (x : Arith.Env I) (z : Arith.Env l.Captures)
    (v : Point M l.Payload) :
    Traces.round M (source M (cycle l)) (framePoint M l x z v) =
      Tree.bind (repeatStep M l x z v)
        (fun r => Tree.ret (r.map (frameExit M l x z) (framePoint M l x z))) :=
  Proofs.round_eq M l x z v

/-- The same change of representation commutes with least iteration,
including a computation that never reaches an exit. -/
theorem feedback_eq (l : SCF.IfWhile.LoopArm O I J) (x : Arith.Env I) (z : Arith.Env l.Captures)
    (v : Point M l.Payload) :
    Tree.dagger (Traces.round M (source M (cycle l))) (framePoint M l x z v) =
      Tree.bind (Tree.dagger (repeatStep M l x z) v) (fun r => Tree.ret (frameExit M l x z r)) :=
  Proofs.feedback_eq M l x z v

theorem arm_eq (a : SCF.IfWhile.Arm O I J) (env : Arith.Env I) (s : M.State) :
    source M (arm a) (input M env) s = armTree M a env s :=
  Proofs.arm_eq M a env s

variable (p : SCF.IfWhile.Program O I R) (x : Arith.Env I) (s : M.State)

/-- Closure conversion agrees at every reply, including replies that
the model will exclude when observing the tree. -/
theorem close_eq : source M (close p) (input M x) s = native M p x s :=
  Proofs.close_eq M p x s

theorem lower_tree : target M (lower p) (input M x) s = native M p x s :=
  (Traces.lower_tree M (close p) (input M x) s).trans (close_eq M p x s)

theorem lower_iff (o : Observation M (row R)) :
    treeObserves (target M (lower p) (input M x) s) o ↔ treeObserves (native M p x s) o := by
  rw [lower_tree]

/-- Use the executable grouped machine to study the native program. -/
theorem machine_iff (o : Observation M (row R)) :
    observes (start M (close p) (input M x) s) o ↔ treeObserves (native M p x s) o :=
  (Traces.lower_iff M (close p) (input M x) s o).symm.trans (lower_iff M p x s o)

/-- After any feasible prefix, the machine can resume with the same
remaining behavior as the native tree. -/
theorem path_iff (es : Traces.Trace M) (t : Traces.Behavior M (row R)) :
    (Traces.treeLTS M (Result M (row R))).MTr (native M p x s) es t ↔
      ∃ q, (Traces.machineLTS M (row R)).MTr (start M (close p) (input M x) s) es q ∧
        Traces.denote q = t := by
  rw [← lower_tree, lower, Traces.lower_start]
  exact Traces.path_iff _ _ _

theorem infinite_iff :
    InfiniteTrace Traces.Moves (start M (close p) (input M x) s) ↔
      (Traces.system M (row R)).Div (native M p x s) := by
  rw [← lower_tree]
  exact (Traces.lower_div_iff M (close p) (input M x) s).symm

/-- Compare an independent λ_iter candidate at every native input.
Both directions use the same typed events and endings. -/
theorem candidate_iff (t : Program (Instr O) [row I] (row R)) :
    (∀ e s o, treeObserves (target M t e s) o ↔ treeObserves (target M (lower p) e s) o) ↔
      (∀ x s o, treeObserves (target M t (input M x) s) o ↔ treeObserves (native M p x s) o) := by
  rw [(input_surjective M (I := I)).forall]
  simp only [lower_tree]

/-- A trace equation between two native programs holds exactly when
the same equation holds between their translations. -/
theorem satisfaction (q : SCF.IfWhile.Program O I R) :
    (∀ e s o, treeObserves (target M (lower p) e s) o ↔ treeObserves (target M (lower q) e s) o) ↔
      (∀ x s o, treeObserves (native M p x s) o ↔ treeObserves (native M q x s) o) := by
  rw [candidate_iff]
  simp only [lower_tree]

/-- Equational certificates suffice even for independent λ_iter syntax. -/
theorem validate_candidate {t : Program (Instr O) [row I] (row R)} (h : SSA.Eqv t (lower p)) :
    target M t (input M x) s = native M p x s :=
  (congrFun ((Traces.free M).interp.sound h) _).trans (lower_tree M p x s)

/-- One distinguishing observation rules out an equational certificate. -/
theorem reject_candidate (t : Program (Instr O) [row I] (row R)) (o : Observation M (row R))
    (bad : ¬ (treeObserves (target M t (input M x) s) o ↔ treeObserves (native M p x s) o)) :
    ¬ SSA.Eqv t (lower p) := by
  intro h
  exact bad (by rw [validate_candidate M p x s h])

theorem validate {q : SCF.IfWhile.Program O I R} (h : SSA.Eqv (lower p) (lower q)) :
    native M p x s = native M q x s := by
  rw [← close_eq, ← close_eq, Traces.validate_tree M (c := close p) (d := close q) h]

theorem finite_eq :
    (interpretation M).interp (lower p) (.unit, (input M x, s)) = Traces.outputs M (native M p x s) := by
  rw [← lower_tree, Traces.target_outputs]

end Silmaril.MLIRSSA.Ordered.Loops.Captures
