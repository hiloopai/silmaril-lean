module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IntUn.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamWrites

@[expose] public section

/-! # Proofs: integer unary operators

* `checkInstr_intUnOp`: under the Wasm guard `o.valid t`, production validation types
  `.intUnOp t o` as `[int t] → [int t]` (`numericType?`). `checkInstr_intUnOp_invalid`: without
  the guard, production `checkInstr` fails.
* `node_iunop`: production `Convert.node` is `iunopWax`, in both forms (the `extend .i32` double
  cast and the method call).
* `reifiesW_iunop` and `reifiesP_iunop`: `needsUnfoldable` is true for integer unary operators,
  so these are the generic `reifiesW_hazard` and `reifiesP_hazard` (production's cut through
  `unPre`/`unArg`). A foldable operand is hoisted. The double-cast form is itself
  `Convert.foldable`, so an enclosing hazard hoists it.
* `checkSeq_iunop_invalid`: an invalid operator after any reified operand makes production
  validation fail.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IntUnP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.WritesP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeP (padStack_zero)

theorem popOk_ione (Δ : TypeCtx) (S : List CValType) (t : IntType) :
    popOk Δ (S ++ [Ty.num (.int t)]) [Ty.num (.int t)] = true := by
  unfold popOk
  simp only [List.length_cons, List.length_nil, List.length_append]
  cases t <;> simp <;> with_unfolding_all rfl

theorem checkInstr_intUnOp (C : Context) (S : List CValType) (t : IntType) (o : IntUnOp)
    (hv : o.valid t = true) :
    checkInstr atomC tyOkC C (S ++ [Ty.num (.int t)]) (.intUnOp t o) =
      some (.normal 1 [] [Ty.num (.int t)]) := by
  have hp : parametricCheck? (@tyOkC C.toTypeCtx) C (S ++ [Ty.num (.int t)])
      (.intUnOp t o) = none := rfl
  simp only [checkInstr, directStep, atomC, atomicA?, hp, numericCheck?, numericType?, hv,
    ↓reduceIte, Option.bind_some, finishCheck, popOk_ione]
  rfl

theorem checkInstr_intUnOp_invalid (C : Context) (S : List CValType) (t : IntType) (o : IntUnOp)
    (hv : o.valid t = false) :
    checkInstr atomC tyOkC C S (.intUnOp t o) = none := by
  have hp : parametricCheck? (@tyOkC C.toTypeCtx) C S (.intUnOp t o) = none := rfl
  simp only [checkInstr, directStep, atomC, atomicA?, hp, numericCheck?, numericType?, hv,
    Bool.false_eq_true, ↓reduceIte, Option.bind_none]
  rfl

theorem node_iunop (tys' : List Silmaril.Wasm.SubType) (d : Nat) (t : IntType) (o : IntUnOp)
    (a : Wax.Full.Instr Wax.Full.Loc) :
    Convert.node tys' d (.intUnOp t o) [a] [] = .ok (iunopWax o a, []) := by
  rcases o with _ | _ | _ | s
  · rfl
  · rfl
  · rfl
  · cases s <;> rfl

theorem hasParams_iunop (o : IntUnOp) (a : Wax.Full.Instr Wax.Full.Loc) :
    Convert.hasParams (iunopWax o a) = false := by
  rcases o with _ | _ | _ | s
  · rfl
  · rfl
  · rfl
  · cases s <;> rfl

theorem reifiesW_iunop {C : Context} {t : IntType} (o : IntUnOp) (hv : o.valid t = true)
    {ca : List Instr} {ws : List Nat} {xa : Fold.Term} {pa : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa : Wax.Full.Instr Wax.Full.Loc} (ha : ReifiesW C ca (.int t) ws xa pa wa) :
    ReifiesW C (ca ++ [.intUnOp t o]) (.int t) ws
      (.node (Fold.head (.intUnOp t o)) 0 [xa] []) (unPre pa wa) (iunopWax o (unArg wa)) :=
  reifiesW_hazard ha (checkInstr_intUnOp C · t o hv) (fun _ => rfl) rfl rfl
    (fun tys' d a => node_iunop tys' d t o a) (hasParams_iunop o)

theorem reifiesP_iunop {C : Context} {t : IntType} (o : IntUnOp) (hv : o.valid t = true)
    {ca : List Instr} {xa : Fold.Term} {pa : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa : Wax.Full.Instr Wax.Full.Loc} (ha : ReifiesP C ca (.int t) xa pa wa) :
    ReifiesP C (ca ++ [.intUnOp t o]) (.int t)
      (.node (Fold.head (.intUnOp t o)) 0 [xa] []) (unPre pa wa) (iunopWax o (unArg wa)) :=
  reifiesP_hazard ha (checkInstr_intUnOp C · t o hv) (fun _ => rfl) rfl rfl
    (fun tys' d a => node_iunop tys' d t o a) (hasParams_iunop o)

/-- An invalid operator after any operand is rejected by production validation. -/
theorem checkSeq_iunop_invalid {C : Context} {t : IntType} (o : IntUnOp) (hv : o.valid t = false)
    {ca : List Instr} {ws : List Nat} {xa : Fold.Term} {pa : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa : Wax.Full.Instr Wax.Full.Loc} (ha : ReifiesW C ca (.int t) ws xa pa wa)
    (S : List CValType) (g : Option (List CValType)) (rest : List Instr) :
    checkSeq atomC tyOkC C S false g (ca ++ [.intUnOp t o] ++ rest) = none := by
  rw [List.append_assoc, ha.check, List.singleton_append]
  simp only [checkSeq, padFor, Bool.false_eq_true, ↓reduceIte, padStack_zero,
    checkInstr_intUnOp_invalid C _ t o hv]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IntUnP
