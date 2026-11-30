module

public import Silmaril.Semantics.Rust.RustBelt.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Cell

public section

/-!
# RustBelt `Cell` preservation theorems

General preservation theorems showing that every successful `step` and every
`AdmittedTrace` leaves `State.ordinaryWord` unchanged at every location. Proofs live in
`Silmaril.Proofs.Semantics.Rust.RustBelt.Cell`; concrete trace examples live in
`Silmaril.Semantics.Rust.RustBelt.Tests`.
-/

namespace Silmaril.Semantics.Rust.RustBelt

/-- A successful call preserves the ordinary-slot view at every location. -/
theorem step_preserves_ordinary {initial final : State} {action : Action}
    {observation : Observation} (success : step initial action = .ok (final, observation))
    (location : Location) : final.ordinaryWord location = initial.ordinaryWord location :=
  Proofs.Semantics.Rust.RustBelt.step_preserves_ordinary success location

/-- Ordinary shared words retain their initial values across every admitted trace. -/
theorem admittedTrace_preserves_ordinary {initial final : State} {actions : List Action}
    {observations : List Observation} (admitted : AdmittedTrace initial actions final observations)
    (location : Location) : final.ordinaryWord location = initial.ordinaryWord location :=
  Proofs.Semantics.Rust.RustBelt.admittedTrace_preserves_ordinary admitted location

end Silmaril.Semantics.Rust.RustBelt
