module

public import Silmaril.Dwarf.Frame.Recovery.Defs
import Silmaril.Proofs.Dwarf.Frame.Recovery

/-! # Scalar virtual unwind and snapshot validation -/

public section

namespace Silmaril.Dwarf.Frame

/-- CFA recovery agrees exactly with the signed displacement or expression relation. -/
theorem CfaRule.recover_iff (rule : CfaRule) (m : Machine) (eval : Evaluator) (v : Nat) :
    rule.recover m eval = .ok v ↔ rule.Holds m eval v :=
  Silmaril.Proofs.Dwarf.Frame.cfa_ok rule m eval v

/-- Load rules require a word observation. Value rules require no load. -/
theorem Rule.recover_iff (rule : Rule) (m : Machine) (cfa r : Nat) (eval : Evaluator) (v : Nat) :
    rule.recover m cfa r eval = .ok v ↔ rule.Holds m cfa r eval v :=
  Silmaril.Proofs.Dwarf.Frame.column_ok rule m cfa r eval v

/-- Sound and complete for the supplied observations and interpreter. -/
theorem validate_iff (rules : Rules) (returnReg : Nat) (m : Machine) (s : Snapshot)
    (eval : Evaluator) :
    validate rules returnReg m s eval = .ok () ↔ Agrees rules returnReg m s eval :=
  Silmaril.Proofs.Dwarf.Frame.validate_ok rules returnReg m s eval

end Silmaril.Dwarf.Frame
