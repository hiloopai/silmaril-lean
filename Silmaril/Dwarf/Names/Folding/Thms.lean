module

public import Silmaril.Dwarf.Names.Folding.Defs
import Silmaril.Proofs.Dwarf.Names.Folding

/-! # Exact interval lookup and 32-bit polynomial hashing -/

public section
namespace Silmaril.Dwarf.Names.Folding

theorem simple_iff (ch : Char) (j : Nat) :
    (simple ch).toNat = j ↔ Maps ranges ch.toNat j :=
  Proofs.Dwarf.Names.Folding.simple_iff ch j

theorem hash_sound {bs : List UInt8} {h : Nat} (ok : hash? bs = some h) : HasHash bs h :=
  Proofs.Dwarf.Names.Folding.hash ok

theorem hash_iff (bs : List UInt8) (h : Nat) : hash? bs = some h ↔ HasHash bs h :=
  ⟨hash_sound, Proofs.Dwarf.Names.Folding.complete⟩

theorem HasHash.bound {bs : List UInt8} {h : Nat} (ok : HasHash bs h) : h < 2^32 := by
  obtain ⟨_, _, _, rfl⟩ := ok
  exact Nat.mod_lt _ (by decide)

end Silmaril.Dwarf.Names.Folding
