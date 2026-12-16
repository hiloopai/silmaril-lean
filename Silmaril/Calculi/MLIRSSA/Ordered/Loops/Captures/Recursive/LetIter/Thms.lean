module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Thms
public import Silmaril.Calculi.SSABridge.Reflection.Thms

/-! # Validate ordered recursive MLIR with native LetIter equations

The native candidate uses the positional instruction signature of the
lowered λ_iter program. Interpret it in the same free action model as
the lowering. The source calculus and its soundness theorem are by
Neel Krishnaswami. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive

open Silmaril.MLIR
open Silmaril.Calculi.SSABridge (Op context toIter typeCode toIter_typed toIter_eqv_iff)
open Silmaril.Calculi.SSABridge.Reflection (Typed eval_sound eval_toIter)
open Silmaril.Isotope.LetIter.LocallyNameless (AbortEquiv Tm)

variable {O : Pure.OpSignature} (M : Model (Instr O)) {Γ R : Ctx}
  (c : Block O Γ (.yield R)) {t : Tm Empty (Op (sig (Instr O))) 1}

/-- A separately typed native term may change intermediate types and loop states.
An abort-extended equation suffices for equality of the entire action tree. -/
theorem validate_native (ht : Typed [frame [row Γ]] t (outcome (row R)))
    (h : AbortEquiv false .nil (context (S := sig (Instr O)) [frame [row Γ]]) t (toIter (lower c))
      (typeCode (outcome (row R)))) (x : Arith.Env Γ) (s : M.State) :
    Silmaril.Calculi.SSABridge.Reflection.eval (Traces.free M).interp ht
      (.unit, (input M x, s)) = behavior M c x s := by
  have eq := (eval_sound (Traces.free M).interp ht (toIter_typed (lower c)) h).trans
    (eval_toIter (Traces.free M).interp (lower c))
  exact (congrFun eq _).trans (lower_tree M c x s)

/-- The closed machine and the native interpretation admit exactly the same
ordered observations, including blocked requests and both forms of infinite run. -/
theorem native_observes_iff (ht : Typed [frame [row Γ]] t (outcome (row R)))
    (h : AbortEquiv false .nil (context (S := sig (Instr O)) [frame [row Γ]]) t (toIter (lower c))
      (typeCode (outcome (row R)))) (x : Arith.Env Γ) (s : M.State) (o : Traces.Observation M (row R)) :
    Traces.observes (Traces.start M (close c) (input M x) s) o ↔
      Traces.treeObserves (Silmaril.Calculi.SSABridge.Reflection.eval (Traces.free M).interp ht
        (.unit, (input M x, s))) o := by
  rw [validate_native M c ht h]
  exact machine_iff M c x s o

/-- A native certificate for two lowerings implies satisfaction in each
ordered model of the generated MLIR signature. -/
theorem Indexed.holds_of_native (d : Block O Γ (.yield R))
    (h : AbortEquiv false .nil (context (S := sig (Instr O)) [frame [row Γ]])
      (toIter (lower c)) (toIter (lower d)) (typeCode (outcome (row R)))) :
    (Indexed.equation c d).Holds (Indexed.model M) :=
  Indexed.holds_of_eqv c d M (toIter_eqv_iff.mp h)

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive
