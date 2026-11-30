module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris.ProgramLogic

/-- The explicit syntax derivation checks allocation, sum construction, moving and deletion. -/
theorem move_sum_derived {L : LocalCtx} : Body "return" L ["return"] [] moveSumBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.move_sum_derived

def moveSumMain : Value := mainValue (fun _ => move_sum_derived)

/-- Closed adequacy from the syntax derivation of the example. -/
theorem move_sum_adequate :
    adequate .NotStuck (entry moveSumMain) Heap.empty (fun _ _ => True) :=
  main_adequate (fun _ => move_sum_derived)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
