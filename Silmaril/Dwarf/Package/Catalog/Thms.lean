module

public import Silmaril.Dwarf.Package.Catalog.Defs
public import Silmaril.Dwarf.Package.Units.Thms
public import Silmaril.Dwarf.Types.Entries.Closure.Thms
public import Silmaril.Dwarf.Types.Signatures.Thms
import Silmaril.Proofs.Dwarf.Package.Catalog.Check

public section
namespace Silmaril.Dwarf.Package
open Types.Entries.Closure (Table Compiler)

variable {src : Input} {cfg : Config} {b : Bundle}

/-- Success covers both index images, every original split unit and all primary signatures. -/
theorem read_sound (h : Package.read src cfg = .ok b) :
    b.src = src ∧ b.config = cfg ∧ b.Valid :=
  Proofs.Dwarf.Package.Catalog.valid h

/-- Both actual units are uniquely paired and the skeleton is backed by executable bytes. -/
theorem Bundle.pair_sound {exe : Executable} {pos id : Nat} {pair : Pair}
    (ok : b.pair exe pos id = .ok pair) : pair.Backed b exe pos id :=
  Proofs.Dwarf.Package.Catalog.pairing ok

/-- The selected source links to the root of an independently checked storage closure. -/
theorem Bundle.verifyType_sound {source target : Info.Target} {expected : Nat} {origin : Types.BitOrigin}
    {key : Table → Nat → Nat} {ir : Compiler} {t : Table}
    (h : b.verifyType source expected origin key ir = .ok (target, t)) :
    source ∈ Types.Entries.Closure.catalogEntries b.info.catalog ∧
    (∃ a ref, source.die.attribute 0x49 = some a ∧ a.reference? = some ref ∧
      Types.Signatures.Linked b.types source.owner.header.id ref target) ∧
    t.Complies b.info [target] origin b.config.profile ∧ t.Agrees (key t) ir ∧
    ∃ i : Nat, t.targets[i]? = some target ∧ t.graph.Correct i (key t) ir.shapes expected :=
  Proofs.Dwarf.Package.Catalog.storage h

end Silmaril.Dwarf.Package
