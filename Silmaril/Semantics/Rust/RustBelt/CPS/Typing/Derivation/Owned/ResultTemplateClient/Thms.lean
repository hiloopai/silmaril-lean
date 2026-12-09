module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ResultTemplateClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationResultTemplateClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ResultTemplateClient

open Iris.ProgramLogic

theorem derived : MainDerivation "return" body :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ResultTemplateClient.derived

theorem adequate_result_template :
    adequate .NotStuck (entry (mainValue derived)) Heap.empty (fun _ _ => True) :=
  main_adequate derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ResultTemplateClient
