module

public import Silmaril.Wasm.Component.ForthEngine.Interface.Scalar
public import Silmaril.Wasm.Component.ForthEngine.Surface.Thms
import Silmaril.Proofs.Wasm.Component.ForthEngine.Interface

/-! # Correctness of the Forth engine's direct scalar interface -/

public section
namespace Silmaril.Wasm.ForthEngineComponent
open Component.Reference Component.Reference.DirectLift Execution.Core

variable {P : Numerics.Profile} {registered : Bool} {addr : Method → Nat} {s : Store Nat}

/-- Typed named entries in the prepared host-free store form one scalar instance. -/
theorem scalar_ok (ok : StoreOk s)
    (noHost : ∀ fi ∈ s.funcs, ∀ h, fi.code ≠ .host h)
    (typed : ∀ e ∈ Method.all registered, ∃ fi, s.funcs[addr e]? = some fi ∧
      Validation.Expand fi.type (fnOf e.export_.ty.flat).toComp) :
    (scalar registered addr s).WellFormed s :=
  Proofs.scalar_ok ok noHost typed

/-- Every enabled request has a bound query with exactly the named
Component arguments and the corresponding Core address and arguments. -/
theorem query_exists (i : Input registered) :
    ∃ q : Session.Query (scalar registered addr s),
      Session.Bound (P := P) (methodFuncs registered addr) (methodExports registered) q ∧
      q.export_ = i.method.export_ ∧ q.named = i.named ∧
      (scalar registered addr s).addr q.question.1 = addr i.method ∧
      q.question.2.val = i.request.args :=
  Proofs.query_exists i

end Silmaril.Wasm.ForthEngineComponent
