module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ConsequenceClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationConsequenceClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ConsequenceClient

open Iris.ProgramLogic

/-- Membership weakening alone cannot offer the caller's actual slot vector. -/
theorem offered_lookup_requires_conversion (L : LocalCtx) :
    ¬ LocalTargets.Lookup [LocalTarget.framed "dispose" L (expectedSlots)] "dispose" L offeredSlots :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ConsequenceClient.offered_lookup_requires_conversion L

/-- The selected branch uses contravariant consequence before the local jump. -/
theorem consequence_client_derived : MainDerivation "return" body :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ConsequenceClient.consequence_client_derived

theorem consequence_client_adequate :
    adequate .NotStuck (entry (mainValue consequence_client_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate consequence_client_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ConsequenceClient
