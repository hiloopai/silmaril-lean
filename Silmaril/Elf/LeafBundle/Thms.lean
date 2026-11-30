module

public import Silmaril.Elf.LeafBundle.Defs
import Silmaril.Proofs.Elf.LeafBundle.Sound

public section

namespace Silmaril.Elf.LeafBundle

theorem checkBody_sound {signature : Signature} {slice : Slice} {body : Body signature}
    (h : checkBody signature slice body = true) : BodySyntax signature slice body :=
  Proofs.Elf.LeafBundle.checkBody_sound h

theorem checkBody_runtime {signature : Signature} {slice : Slice} {body : Body signature}
    (h : checkBody signature slice body = true) : BodyRuntime signature slice body :=
  Proofs.Elf.LeafBundle.checkBody_runtime h

theorem Bundle.check_sound {manifest : Manifest} {inventory : List BuildReceipt} {bundle : Bundle}
    (h : bundle.check manifest inventory = true) : bundle.Valid manifest inventory :=
  Proofs.Elf.LeafBundle.bundle_sound h

theorem Bundle.row_checked {manifest : Manifest} {inventory : List BuildReceipt}
    {bundle : Bundle} {build : Build} {offer : OfferedRow} {slice : Slice} {extent : Extent}
    {body : Body offer.row.declaration.signature}
    (h : bundle.check manifest inventory = true) (member : build ∈ bundle.builds)
    (row : offer ∈ build.rows) (bound : offer.Binds slice extent body) :
    slice.check build.artifact = true ∧ slice.extent = extent ∧
      checkBody offer.row.declaration.signature slice body = true :=
  Proofs.Elf.LeafBundle.bundle_row_checked h member row bound

end Silmaril.Elf.LeafBundle
