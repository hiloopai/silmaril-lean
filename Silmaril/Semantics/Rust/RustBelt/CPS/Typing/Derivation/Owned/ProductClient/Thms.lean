module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ProductClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationProductClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProductClient

open Iris.ProgramLogic

/-- Project the tagged field of a product with a zero-width sibling,
inspect its tag, then restore the product and free the original allocation.
The unrelated allocation is retained through both case steps. -/
theorem product_case_derived {L : LocalCtx} : Body "return" L ["return"] [] productCaseBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProductClient.product_case_derived

def productCaseMain : Value := mainValue (fun _ => product_case_derived)

/-- Closed adequacy for the product projection and sum case client. -/
theorem product_case_adequate :
    adequate .NotStuck (entry productCaseMain) Heap.empty (fun _ _ => True) :=
  main_adequate (fun _ => product_case_derived)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProductClient
