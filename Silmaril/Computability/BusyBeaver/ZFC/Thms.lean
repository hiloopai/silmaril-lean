module

public import Silmaril.Computability.BusyBeaver.ZFC.Defs
public import Silmaril.Computability.BusyBeaver.Uniform.Thms
import Silmaril.Proofs.Computability.BusyBeaver.ZFCSearch

public section

namespace Silmaril.Computability.BusyBeaver.ZFC

open Silmaril.Logic.Halting.ZFC

/-- Minimization succeeds exactly when native scoped ZFC derives bottom. -/
theorem refutationSearch_dom (input : Nat) : (refutationSearch input).Dom ↔ Provable .bot :=
  Proofs.Computability.BusyBeaver.ZFC.refutationSearch_dom input

/-- Mathlib partial recursiveness of the search follows from computability of its exact test. -/
theorem refutationSearch_partrec (effective : Computable Certificates.Godel.coding.check) :
    Partrec refutationSearch :=
  Proofs.Computability.BusyBeaver.ZFC.refutationSearch_partrec effective

/-- A computable realization of the exact refutation test suffices for a typed blank-start
table whose halting is equivalent to native refutability. -/
theorem exists_blankStart_of_computable_check
    (effective : Computable Certificates.Godel.coding.check) :
    ∃ p : Program, p.machine.haltTime.Dom ↔ Provable .bot :=
  Proofs.Computability.BusyBeaver.ZFC.exists_blankStart_of_computable_check effective

end Silmaril.Computability.BusyBeaver.ZFC
