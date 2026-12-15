module

public import Silmaril.Wasm.Instructions

/-! # The straight-line fragment used to read operands and commit writes -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Reflection

/-- Literals, integer operators, local reads and integer memory accesses.
These instructions can trap or be stuck on invalid operands. Their successful
steps produce only values and leave the frame unchanged. -/
inductive Scalar : Instr → Prop where
  | const {t c} : Scalar (.intConst t c)
  | unary {t u} : Scalar (.intUnOp t u)
  | binary {t b} : Scalar (.intBinOp t b)
  | test {t q} : Scalar (.intTestOp t q)
  | rel {t r} : Scalar (.intRelOp t r)
  | get {x} : Scalar (.localGet x)
  | load {t packed x a} : Scalar (.intLoad t packed x a)
  | store {t packed x a} : Scalar (.intStore t packed x a)

end Silmaril.Wasm.Execution.ForthEngine.Step.Reflection
