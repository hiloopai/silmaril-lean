module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.SharedCopyClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationSharedCopyClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.SharedCopyClient

open Iris.ProgramLogic

/-- End the shorter loan to recover the longer unique view, then end the
longer loan to recover and free the original allocation. -/
theorem shared_copy_aliases_derived : MainDerivation "return" body :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.SharedCopyClient.shared_copy_aliases_derived

theorem shared_copy_aliases_adequate :
    adequate .NotStuck (entry (mainValue shared_copy_aliases_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate shared_copy_aliases_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.SharedCopyClient
