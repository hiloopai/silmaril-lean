module

public import Silmaril.Dwarf.Names.Links.Defs
public import Silmaril.Dwarf.Info.Traversal.Thms
import Silmaril.Proofs.Dwarf.Names.Links
import Silmaril.Proofs.Dwarf.Names.Check

/-! # Name-index linkage to independent DWARF catalogs -/

public section
namespace Silmaril.Dwarf.Names.Links
open Index
variable {c : Context} {cat : Info.Catalog} {t : Info.Target} {r : UnitRef}
  {obj off fuel : Nat} {tab : Table} {x : Entry}

theorem owner_iff {u : Info.DebugUnit} : owner cat obj r = .ok u ↔ Identifies cat obj r u :=
  Proofs.Dwarf.Names.Links.owner_iff

theorem target_iff : target cat obj r off = .ok t ↔ AtDie cat obj r off t :=
  Proofs.Dwarf.Names.Links.target_iff

theorem AtDie.unique {v : Info.Target} (h : AtDie cat obj r off t) (k : AtDie cat obj r off v) :
    t = v :=
  Except.ok.inj ((target_iff.mpr h).symm.trans (target_iff.mpr k))

theorem Nearest.decreasing {u : Info.DebugUnit} {d : Info.Die} {indexed : List Nat}
    (h : Nearest u indexed off d) : off < d.pos :=
  Proofs.Dwarf.Names.Links.decreasing h

theorem checkHash_sound {n : Nat} (h : checkHash c t n fuel = .ok ()) : HashMatches c t n :=
  Proofs.Dwarf.Names.Links.hash h

theorem effective_sound {ctx : Info.Context} {attr : Nat} {bs : Option (List UInt8)}
    (h : effective ctx attr t fuel = .ok bs) : Effective ctx attr t bs :=
  Proofs.Dwarf.Names.Links.inherited h

theorem checkEntry_sound {bs : Option (List UInt8)}
    (h : checkEntry c obj tab bs x fuel = .ok t) : Describes c obj tab bs x t :=
  Proofs.Dwarf.Names.Links.entry h

theorem check_sound (h : check c obj tab fuel = .ok ()) : Linked c obj tab :=
  Proofs.Dwarf.Names.Links.checked h

theorem Linked.lookup {bs : List UInt8} (ok : Linked c obj tab) (h : x ∈ tab.lookup bs) :
    ∃ t, Describes c obj tab (some bs) x t :=
  Proofs.Dwarf.Names.Links.found ok h

theorem checkPublic_sound {k : PublicKind} {s : PublicSet}
    (h : checkPublic c obj k s fuel = .ok ()) : PublicLinked c obj k s :=
  Proofs.Dwarf.Names.Links.publicSet h

theorem localObject_sound {p : Info.Profile} {e : Wire.Endian} {sections : Info.Sections}
    (h : localObject p e obj sections = .ok c) :
    ∃ i, Info.Traversal.Complete p e sections obj .info i ∧ c.info.catalog.units = i.units ∧
      c.info.endian = e ∧ c.info.sections obj = sections :=
  Proofs.Dwarf.Names.Links.object h

theorem readChecked_sound {src rest : Wire.Cursor} {profile : Profile}
    (h : readChecked c obj src profile fuel = .ok (tab, rest)) :
    Linked c obj tab ∧ ∃ str, c.info.sections obj .str = some str ∧
      Encodes c.info.endian str profile src tab rest :=
  Proofs.Dwarf.Names.Links.read h

end Silmaril.Dwarf.Names.Links
