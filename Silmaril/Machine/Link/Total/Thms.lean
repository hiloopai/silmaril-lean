module

public import Silmaril.Machine.Link.Total.Defs
import Silmaril.Proofs.Machine.Link.Total.Compose

@[expose] public section
namespace Silmaril.Machine.Link.Total

open Silmaril.Formats.ELF (Header)
open Silmaril.Formats.ELF.Link (Relocator)
open Contract (Image Extends)
open Silmaril.Machine.Link.Unit (TU Entry)

universe u
variable {Tag : Type} {Spec : Type u} [DecidableEq Tag]
  {accepts : Header → Bool} {relocate : Relocator} {policy : Abi.Policy Tag}
  {units : List (TU Tag Spec)} {L : Logic Spec} {ctx : Image}

/-- Discharge internal imports in provider order, at the addresses and with the
sections induced by the same successful link. -/
theorem Linked.compose (link : Linked accepts relocate policy units)
    (sectionLocal : Unit.SectionLocal relocate) {rank : Nat → Nat} {external : List (Entry Tag Spec)}
    (context : Extends link.image ctx) (bodies : link.Local L ctx)
    (imports : link.Imports L rank external) (externals : link.Externals L ctx external) :
    link.Exports L ctx :=
  Proofs.compose link sectionLocal context bodies imports externals

end Silmaril.Machine.Link.Total
