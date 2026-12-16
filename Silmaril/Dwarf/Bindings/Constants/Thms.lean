module

public import Silmaril.Dwarf.Bindings.Constants.Defs
public import Silmaril.Dwarf.Bindings.Sections.Thms
import Silmaril.Proofs.Dwarf.Bindings.Constants

/-! # Snapshot and representation contracts for constant storage -/

public section
namespace Silmaril.Dwarf.Bindings

variable {spec : Constant.Spec} {a : Info.Attribute} {bs : List UInt8}

theorem Constant.pattern_lt {x : Int} (fit : spec.Fits x) : spec.pattern x < spec.modulus :=
  Proofs.Dwarf.Bindings.Constants.pattern_lt fit

theorem Constant.encode_sound (ok : Constant.encode spec a = .ok bs) : Constant.Encoded spec a bs :=
  Proofs.Dwarf.Bindings.Constants.encode_sound ok

theorem validateConstant_sound {cat : Info.Catalog} {profile : Info.Profile} {tables : LocalTables}
    {id : DieId} {pc : Nat} {m : Location.Machine} {truth : Result (Observation Location.Expected)}
    (ok : validateConstant cat profile tables id pc spec m truth = .ok ()) :
    pc = m.pc ∧ ∃ b t a bs expected, Projection.Describes cat tables id b ∧
      Info.AtDestination cat (.info id.object id.offset) t ∧
      t.die.attribute 2 = none ∧ t.die.attribute 0x1c = some a ∧
      Constant.Encoded spec a bs ∧ b.owner.Active pc ∧ expected.bits = 8 * spec.bytes ∧
      truth = .ok (b.observe expected) ∧
      Location.AtPCTrue b.locationScope (.single (.whole (.implicit bs))) m none expected :=
  Proofs.Dwarf.Bindings.Constants.validateConstant_sound ok

end Silmaril.Dwarf.Bindings
end
