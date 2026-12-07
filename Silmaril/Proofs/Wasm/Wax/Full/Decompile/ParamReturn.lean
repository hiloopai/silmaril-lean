module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Return.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamReify

@[expose] public section

/-! # Proofs: a trailing `return` of a value

* `check_return_end`: production `checkSeq` on `[return]`, from a stack ending in the returned value,
  against the function result as goal. `return` is a polymorphic step (`stepB`). The rest of the
  body, which is empty, is checked in polymorphic mode from the empty stack. `endPad` pads one
  `BOT`, and `BOT` is a subtype of every numeric type.
* `reifiesR_return`: from a value with recorded writes (`ReifiesW`), appending `return` gives
  `ReifiesR`. The fold takes the value as the one operand of a zero-result node. Conversion is
  `assemble1` with `returnWax`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ReturnP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem check_return_end (C : Context) (S : List CValType) (nt : NumType)
    (hr : C.return_ = some [Ty.num nt]) :
    checkSeq atomC tyOkC C (S ++ [Ty.num nt]) false (some [Ty.num nt]) [.return_] =
      some ([Ty.num nt], [], 0) := by
  have h1 : topSub C.toTypeCtx (S ++ [Ty.num nt]) [Ty.num nt] = true := by
    simp only [topSub, List.length_append, List.length_singleton, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show S.length + 1 - 1 = S.length by omega, List.drop_left]
    cases nt <;> rename_i x <;> cases x <;> rfl
  have h2 : resSub C.toTypeCtx [Ty.botv] [Ty.num nt] = true := by
    cases nt <;> rename_i x <;> cases x <;> rfl
  have h3 : resOk tyOkC C.toTypeCtx [Ty.num nt] = true := by
    cases nt <;> rename_i x <;> cases x <;> rfl
  simp [checkSeq, checkInstr, directStep, hr, padFor, padStack, stepB, endPad, h1, h2, h3]

theorem reifiesR_return {C : Context} {ca : List Silmaril.Wasm.Instr} {nt : Silmaril.Wasm.NumType}
    {ws : List Nat} {xa : Fold.Term} {pa : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa : Wax.Full.Instr Wax.Full.Loc}
    (hr : C.return_ = some [Ty.num nt]) (ha : ReifiesW C ca nt ws xa pa wa) :
    ReifiesR C (ca ++ [.return_]) nt ws (.node (Fold.head .return_) 0 [xa] []) pa
      (returnWax wa) where
  check S := by rw [ha.check S _ [.return_], check_return_end C S nt hr]
  fold S stk := by
    rw [ha.fold S stk [.return_]]
    have h1 : topSub C.toTypeCtx (S ++ [Ty.num nt]) [Ty.num nt] = true := by
      simp only [topSub, List.length_append, List.length_singleton, Bool.and_eq_true,
        decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      rw [show S.length + 1 - 1 = S.length by omega, List.drop_left]
      cases nt <;> rename_i x <;> cases x <;> rfl
    simp [Fold.foldSeq, Stack.oracle, Stack.step, checkInstr, directStep, hr, padFor, padStack,
      stepB, h1, Fold.push, Fold.takeArgs, Fold.foldBodies]
  conv tys d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv]
    simp only [bind, Except.bind, pure, Except.pure]
    exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.assemble1 tys d
      (Fold.head .return_) returnWax rfl rfl
      (fun _ => rfl) pa wa ha.noParams

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ReturnP
