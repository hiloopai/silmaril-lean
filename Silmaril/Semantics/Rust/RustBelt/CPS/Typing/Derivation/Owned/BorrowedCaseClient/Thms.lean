module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.BorrowedCaseClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationBorrowedCaseClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.BorrowedCaseClient

open Iris.ProgramLogic

theorem borrowed_case_client_derived : MainDerivation "return" body :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.BorrowedCaseClient.borrowed_case_client_derived

theorem borrowed_case_client_adequate :
    adequate .NotStuck (entry (mainValue borrowed_case_client_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate borrowed_case_client_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.BorrowedCaseClient
