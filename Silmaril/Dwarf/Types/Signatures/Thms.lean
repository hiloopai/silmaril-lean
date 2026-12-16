module

public import Silmaril.Dwarf.Types.Signatures.Defs
import Silmaril.Proofs.Dwarf.Types.Signatures.Digest
import Silmaril.Proofs.Dwarf.Types.Signatures.Links
import Silmaril.Proofs.Dwarf.Types.Signatures.Stream
import Silmaril.Proofs.Dwarf.Types.Signatures.Verification

/-! # Checked type identification and links -/

public section
namespace Silmaril.Dwarf.Types.Signatures

theorem MD5.pad_blocks (bs : List UInt8) :
    (MD5.pad bs).length % 64 = 0 ∧ bs.length + 9 ≤ (MD5.pad bs).length :=
  Proofs.Dwarf.Types.Signatures.pad_blocks bs

theorem MD5.digest_length (bs : List UInt8) : (MD5.digest bs).length = 16 :=
  Proofs.Dwarf.Types.Signatures.digest_length bs

/-- Serialized signatures preserve the last eight digest octets in either object byte order. -/
theorem MD5.signature_bytes (e : Wire.Endian) (bs : List UInt8) :
    MD5.signature e bs < 2 ^ 64 ∧
      Wire.encode e 8 (MD5.signature e bs) = (MD5.digest bs).drop 8 :=
  Proofs.Dwarf.Types.Signatures.signature_bytes e bs

variable {c : Context} {src : Info.UnitId} {ref : Info.Reference}
  {t : Info.Target} {u : Info.DebugUnit} {fuel : Nat}

/-- The declaration reference and its destination are independently unique. -/
theorem Context.resolveType_sound (h : c.resolveType src ref = .ok t) : Linked c src ref t :=
  Proofs.Dwarf.Types.Signatures.resolved h

/-- Success gives a derivation with valid back-references and no traversal limit. -/
theorem Context.flatten_sound {bs : List UInt8} (h : c.flatten t fuel = .ok bs) :
    Derives c [t] [.entry t true] bs :=
  Proofs.Dwarf.Types.Signatures.emitted h

/-- Every derivable description succeeds at all sufficiently large traversal limits. -/
theorem Context.flatten_complete {bs : List UInt8} (h : Derives c [t] [.entry t true] bs) :
    ∃ k, ∀ n ≥ k, c.flatten t n = .ok bs :=
  Proofs.Dwarf.Types.Signatures.enough h (by simp)

/-- Two finite derivations cannot give different descriptions for the same input. -/
theorem Derives.unique {xs ys : List UInt8}
    (hx : Derives c [t] [.entry t true] xs) (hy : Derives c [t] [.entry t true] ys) :
    xs = ys :=
  Proofs.Dwarf.Types.Signatures.unique hx hy

/-- The primary's location and signature octets agree with the unit header. -/
theorem Context.verifyUnit_sound (h : c.verifyUnit u fuel = .ok t) : Primary c u t :=
  Proofs.Dwarf.Types.Signatures.unit h

/-- The relational primary check is also sufficient when given enough traversal steps. -/
theorem Context.verifyUnit_complete (h : Primary c u t) :
    ∃ k, ∀ n ≥ k, c.verifyUnit u n = .ok t :=
  Proofs.Dwarf.Types.Signatures.unitComplete h

/-- One recomputed signature per type unit, in catalog order. -/
theorem Context.verifyCatalog_sound {ts : List Info.Target}
    (h : c.verifyCatalog fuel = .ok ts) : Checked c ts :=
  Proofs.Dwarf.Types.Signatures.catalog h

/-- The link ends at a recomputed primary in a structurally checked catalog. -/
theorem Context.verifyLink_sound (h : c.verifyLink src ref fuel = .ok t) :
    Linked c src ref t ∧ Primary c t.owner t ∧ ∃ ts, Checked c ts ∧ t ∈ ts :=
  Proofs.Dwarf.Types.Signatures.verified h

/-- The actual declaration signature serializes to the digest suffix of its unique target. -/
theorem Context.verifyLink_declaration
    {decl : Info.Target} {a : Info.Attribute}
    (hd : Info.Resolved c.info.catalog src ref decl)
    (ha : decl.die.attribute 0x69 = some a)
    (h : c.verifyLink src ref fuel = .ok t) :
    ∃ sig bs, a.reference? = some (.signature sig) ∧
      Info.Resolved c.info.catalog decl.owner.header.id (.signature sig) t ∧
      Compatible c decl t ∧ NamesMatch c decl t ∧
      Derives c [t] [.entry t true] bs ∧
      Wire.encode c.info.endian 8 sig = (MD5.digest bs).drop 8 :=
  Proofs.Dwarf.Types.Signatures.declarationBytes hd ha h

end Silmaril.Dwarf.Types.Signatures
