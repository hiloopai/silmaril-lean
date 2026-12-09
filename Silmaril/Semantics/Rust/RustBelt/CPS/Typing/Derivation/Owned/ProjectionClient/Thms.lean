module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ProjectionClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationProjectionClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProjectionClient

open Iris.ProgramLogic

/-- A closed call returns the unique view of the product field at offset
one. The caller reads it, ends its lifetime, and frees the recovered
two-cell product and the separate caller allocation. -/
theorem projected_call_derived : MainDerivation "return" projectedCallBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProjectionClient.projected_call_derived

theorem projected_call_adequate :
    adequate .NotStuck (entry (mainValue projected_call_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate projected_call_derived

/-- Reborrow the field at offset one for a strict child lifetime and
pass the short view through an indexed ordinary call. The first lifetime
end restores the long field loan alongside its siblings. The second
restores the owning product so the caller can free it and its frame. -/
theorem reborrow_call_derived : MainDerivation "return" reborrowCallBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProjectionClient.reborrow_call_derived

theorem reborrow_call_adequate :
    adequate .NotStuck (entry (mainValue reborrow_call_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate reborrow_call_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProjectionClient
