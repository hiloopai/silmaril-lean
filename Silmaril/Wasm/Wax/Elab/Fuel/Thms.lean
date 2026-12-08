module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.FunctionLowering.Thms
import Silmaril.Proofs.Wasm.Wax.ElabFuel

public section

/-! # Syntax-derived fuel for the Wax Core Fragment

`bodyFuel_adequate` discharges both fragment fuel hypotheses of
`Full.Fragment.scalar_function_lowering_commutes` at the budget used by `lowerCore`.
The full pipeline retains its own hypotheses, including the depth condition in `StmtOf`.
Only this proof header needs the scalar specification and commutation results.
-/

namespace Silmaril.Wasm.Wax.Elab

open Full.Fragment

/-- Either dispatcher can reach the expanded loop with its entire budget. -/
theorem instrFuel_lowerWhile (l : Option String) (c : Instr) (s : Option Instr) (b : List Instr) :
    instrFuel (lowerWhile l c s b) + 2 ≤ instrFuel (.while_ l c s b) :=
  Proofs.instrFuel_lowerWhile l c s b

/-- Compound assignment pays for its expansion and the dispatches preceding it. -/
theorem instrFuel_compoundExpansion (x : String) (op : Binop) (v : Instr) :
    instrFuel (compoundExpansion x op v) + 2 = instrFuel (.set x (some op) v) :=
  Proofs.instrFuel_compoundExpansion x op v

/-- The initializer budget meets the depth hypothesis of `fragment_value_scalar`. -/
theorem scalarDepth_lt_instrFuel (e : Instr) : scalarDepth e < instrFuel e :=
  Proofs.scalarDepth_lt_instrFuel e

/-- List traversal and scalar expression dispatch fit even for the last statement. -/
theorem bodyFuel_adequate (es : List Instr) :
    es.length < bodyFuel es ∧ ∀ e ∈ es, scalarDepth e + es.length + 1 < bodyFuel es :=
  Proofs.bodyFuel_adequate es

/-- Scalar bodies emit the specified code and types at the budget used by `lowerCore`. -/
theorem stmts_bodyFuel_scalar {Γ : ScalarLocals} {ctx : FCtx} (env : Env)
    (hv : VarsAgree Γ ctx) {es : List Instr} {cks : List (Code × Scalar)}
    (hc : List.Forall₂ (fun e ck => scalarCode Γ e = some ck) es cks)
    (exp : Option (List Wasm.ValType)) (st : St) :
    ((stmts (bodyFuel es) ctx es exp).run env).run st =
      .ok (((cks.map (·.1)).flatten, cks.map (·.2.core), false), st) :=
  frag_stmts_scalar env hv hc (bodyFuel es) (bodyFuel_adequate es).1 (bodyFuel_adequate es).2 exp st

end Silmaril.Wasm.Wax.Elab
