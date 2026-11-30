module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Thms
public import Mathlib.Computability.Partrec

/-! # Minimization of the native ZFC refutation check -/

public section

namespace Silmaril.Computability.BusyBeaver.ZFC

open Silmaril.Logic.Halting.ZFC

/-- Search for the least accepted code of a closed refutation. The input is ignored,
so any fixed argument, including zero, gives the same search. -/
noncomputable def refutationSearch (_ : Nat) : Part Nat :=
  Nat.rfind (PFun.lift Certificates.Godel.coding.check)

end Silmaril.Computability.BusyBeaver.ZFC
