module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Defs
public import Silmaril.Wasm.Validation.Instructions

/-! Validation under the result labels introduced by the binary dispatch tree. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Proofs

open Validation

variable {C : Context} {selector fallback : Expr} {arms : List Expr}

private theorem branch_ok {cut : BitVec 32} {left right : Expr}
    (test : ExprOk C selector [.i32])
    (hl : ExprOk (C.withLabel [.i32]) left [.i32])
    (hr : ExprOk (C.withLabel [.i32]) right [.i32]) :
    ExprOk C (selector ++ [.intConst .i32 cut, .intRelOp .i32 (.lt .unsigned),
      .if_ (.value (.num (.int .i32))) left right]) [.i32] := by
  have ok : ResultOk C.toTypeCtx [.i32] := by
    intro t ht
    rw [List.mem_singleton.mp ht]
    exact .num _
  have constant : InstrsOk C [.intConst .i32 cut] (.plain [.i32] [.i32, .i32]) :=
    .frame (ts := [.i32]) (.instr (.numeric (.intConst .i32 cut))) ok
  have rel : InstrOk C (.intRelOp .i32 (.lt .unsigned)) (.plain [.i32, .i32] [.i32]) :=
    .numeric (.intRelOp .i32 (.lt .unsigned))
  have br : InstrOk C (.if_ (.value (.num (.int .i32))) left right) (.plain [.i32] [.i32]) :=
    .if_ (t₁ := []) (.value (.num _)) hl hr
  exact .seq test (by simp) (.seq constant (by simp) (.cons rel (by simp) (.instr br)))

private def under (C : Context) (k : Nat) : Context :=
  { C with labels := List.replicate k [.i32] ++ C.labels }

private theorem tree_ok {body : Nat → Expr} {h : Nat}
    (read : ∀ k, k < h → ExprOk (under C k) selector [.i32])
    (leaves : ∀ k, k ≤ h → ∀ i, ExprOk (under C k) (body i) [.i32])
    (tree : Tree) (k : Nat) (bound : k + tree.height ≤ h) :
    ExprOk (under C k) (tree.emit selector body) [.i32] := by
  induction tree generalizing k with
  | leaf i => exact leaves k bound i
  | branch cut left right il ir =>
    have label : (under C k).withLabel [.i32] = under C (k+1) := by
      simp only [under, Context.withLabel, List.replicate_succ, List.cons_append]
    simp only [Tree.height] at bound
    apply branch_ok (read k (by omega))
    · rw [label]
      exact il (k+1) (by omega)
    · rw [label]
      exact ir (k+1) (by omega)

theorem valid
    (read : ∀ k, k < (plan arms.length).height →
      ExprOk { C with labels := List.replicate k [.i32] ++ C.labels } selector [.i32])
    (leaves : ∀ k, k ≤ (plan arms.length).height → ∀ e ∈ fallback :: arms,
      ExprOk { C with labels := List.replicate k [.i32] ++ C.labels } e [.i32]) :
    ExprOk C (emit selector arms fallback) [.i32] := by
  refine tree_ok read ?_ (plan arms.length) 0 (by simp)
  intro k hk i
  apply leaves k hk
  simp only [List.getElem?_toArray]
  cases h : arms[i]? with
  | none => simp
  | some e => exact List.mem_cons_of_mem _ (List.mem_of_getElem? h)

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Proofs
