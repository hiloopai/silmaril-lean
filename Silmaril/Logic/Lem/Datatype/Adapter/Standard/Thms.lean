module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Observation.Thms
public import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Standard

/-! # Record laws for the combined Standard source policy -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Elaboration
variable {t : Surface.Target} {ss : Sources}

/-- Discharges policy inversion for both record forms, including qualified
selectors. Scalar, numeric, class and inline rules cannot override them. -/
theorem GovernsRecords.standard (p : Standard.Prepared t) : GovernsRecords p.groups p.rules :=
  Proofs.standardRecords p

/-- An assertion which selects a Boolean field reads that field in the
final runtime, even if the assertion originated in a typed import. -/
theorem standardSelection (d : Standard.Linked t ss) (c : Claim d.development.world)
    (form : Selection c.scope [] c.source.val) :
    FieldValue (ps := []) (ls := []) d.prepared.groups d.development.world c.scope c.source.val c.term :=
  (GovernsRecords.standard d.prepared).select d.development.files.extension.rules_eq form c.lowers

end Silmaril.Logic.Lem.Datatype.Adapter
