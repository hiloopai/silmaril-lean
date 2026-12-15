module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Semantics

/-! # Ordinary Forth words agree with the list machine's instruction dispatch -/

namespace Silmaril.Wasm.Execution.ForthEngine.Source.Proofs

open Silmaril.Calculi.Forth (StackOp)

public def update (t : Machine.State) : Except Status (List Cell) → Machine.State × Status
  | .ok xs => (t.next xs, .ok)
  | .error e => (t, e)

private theorem grow (b : Bounds) (env : Machine.Env) (t : Machine.State) (x : Cell) :
    Machine.growData b env t x = update t (checkGrowth b env t.data.length (x :: t.data)) := by
  simp only [Machine.growData, Machine.push, checkGrowth, List.length_cons]
  by_cases h : b.data.toNat ≤ t.data.length <;>
    by_cases hs : env.need (t.data.length + 1) = true <;>
      simp [h, hs, update, Nat.lt_succ_iff, show ¬t.data.length + 1 ≤ t.data.length by omega]

public theorem dispatch_data (b : Bounds) (env : Machine.Env) (t : Machine.State)
    (a : Action) (h : a.op ≠ .builtin) :
    Machine.dispatch b env t a.op a.imm = .done (update t (dataStep b env a t.data)) := by
  rcases a with ⟨op, imm, valid⟩
  cases op <;> try contradiction
  all_goals
    rcases t with ⟨ws, pc, _ | ⟨y, _ | ⟨x, tail⟩⟩, ret⟩
  all_goals try rfl
  all_goals try exact congrArg Machine.Action.done (grow b env _ _)
  all_goals simp [Machine.dispatch, Machine.binary, dataStep, calculate, ordinary?,
    Silmaril.Calculi.Forth.Variants.Signed.apply, StackOp.apply, Except.mapError, bind, Except.bind,
    checkGrowth, update,
    Silmaril.Calculi.Forth.Concrete.flag, BitVec.slt_eq_decide, BitVec.toInt_inj]

  case eq.cons.cons | lt.cons.cons => split <;> rfl
  case div.cons.cons => cases Machine.quotient x y <;> simp [Except.map]
  case mod.cons.cons => cases Machine.remainder x y <;> simp [Except.map]
  case rot.cons.cons => cases tail <;> simp

end Silmaril.Wasm.Execution.ForthEngine.Source.Proofs
