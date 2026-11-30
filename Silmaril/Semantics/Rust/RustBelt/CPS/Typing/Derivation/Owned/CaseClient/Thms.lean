module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CaseClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationCaseClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CaseClient

open Iris.ProgramLogic

/-- Both initial tags use the same branch table. The split branch reads the
payload's tag at offset one and rejoins the original freeability. The whole
branch frees the original sum directly. -/
theorem case_main_derived {L : LocalCtx} (wide : Bool) : Body "return" L ["return"] [] (caseBody wide) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CaseClient.case_main_derived wide

def caseMain (wide : Bool) : Value := mainValue (fun _ => case_main_derived wide)

/-- Closed adequacy for either initialized tag. -/
theorem case_main_adequate (wide : Bool) :
    adequate .NotStuck (entry (caseMain wide)) Heap.empty (fun _ _ => True) :=
  main_adequate (fun _ => case_main_derived wide)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CaseClient
