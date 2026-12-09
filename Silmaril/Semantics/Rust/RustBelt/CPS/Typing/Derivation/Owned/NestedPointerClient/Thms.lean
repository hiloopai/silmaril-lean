module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.NestedPointerClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationNestedPointerClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.NestedPointerClient

open Iris.ProgramLogic

theorem nested_pointer_client_derived (kind : BorrowKind) : MainDerivation "return" (body kind) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.NestedPointerClient.nested_pointer_client_derived kind

theorem nested_pointer_client_adequate (kind : BorrowKind) :
    adequate .NotStuck (entry (mainValue (nested_pointer_client_derived kind))) Heap.empty (fun _ _ => True) :=
  main_adequate (nested_pointer_client_derived kind)

theorem nested_unique_client_derived (kind : BorrowKind) : MainDerivation "return" (bodyUnique kind) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.NestedPointerClient.nested_unique_client_derived kind

theorem nested_unique_client_adequate (kind : BorrowKind) :
    adequate .NotStuck (entry (mainValue (nested_unique_client_derived kind))) Heap.empty (fun _ _ => True) :=
  main_adequate (nested_unique_client_derived kind)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.NestedPointerClient
