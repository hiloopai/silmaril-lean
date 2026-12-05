module

public import Silmaril.Logic.Smt.Exchange.Defs
import Silmaril.Proofs.Logic.Smt.Exchange.Correctness

public section

namespace Silmaril.Logic.Smt.Exchange

/-- Successful serialization preserves the original syntax through the actual
byte reader, and hence preserves its `Script.Holds` semantics exactly. -/
theorem emit_roundtrip {s : Script} {bs : List UInt8} (h : emit s = some bs) : Script.ofBytes? bs = some s :=
  Proofs.Logic.Smt.Exchange.emit_roundtrip h

/-- Including protocol commands does not change which logical script was sent. -/
theorem request_roundtrip {s : Script} {values : Bool} {bs : List UInt8}
    (h : request s values = some bs) : Script.ofBytes? bs = some (requestScript s values) :=
  Proofs.Logic.Smt.Exchange.request_roundtrip h

/-- Both solver request variants require a declaration prefix. -/
theorem request_ordered {s : Script} {values : Bool} {bs : List UInt8}
    (h : request s values = some bs) : ordered s = true :=
  Proofs.Logic.Smt.Exchange.request_ordered h

/-- Protocol commands do not change the model predicate. -/
theorem request_holds_iff (s : Script) (values : Bool) (m : Model) : (requestScript s values).Holds m ↔ s.Holds m :=
  Proofs.Logic.Smt.Exchange.request_holds_iff s values m

/-- The accepted model uses the supplied, correctly sorted value for each
declaration. No default can stand in for a requested value. -/
theorem acquired {s : Script} (r : CheckedModel s) {x : String} {ty : Ty} (h : (x, ty) ∈ s.decls) :
    ∃ v, r.values.lookup x = some v ∧ v.hasSort ty = true ∧ r.model x = v :=
  Proofs.Logic.Smt.Exchange.acquired r h

/-- Satisfaction is independently checked, not inferred from the `sat` token. -/
theorem revalidated {s : Script} (r : CheckedModel s) : s.Holds r.model := r.holds

end Silmaril.Logic.Smt.Exchange
