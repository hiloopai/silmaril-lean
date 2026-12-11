module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.Integrity.Freelist.Thms
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.Integrity.Freelist.Defs
public meta import Silmaril.Formats.Sqlite.Integrity.Ownership.Defs

/-! # Regression checks for shared freelist evidence

These checks reuse the existing ownership fixture bytes from
`Integrity/Ownership/data`. They exercise the shared freelist seam as an
integrity/VACUUM caller prototype: tree and overflow claims are recorded test
data, while freelist trunks/leaves are read through `File.freelist?` and
converted to `Ownership.FreelistClaim` by this module. -/
namespace Silmaril.Formats.Sqlite.Integrity.Freelist.Checks

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Integrity

/-- `Ownership/data/owned.db`: rollback journal, no auto-vacuum, one freelist
trunk and 22 leaves. -/
def ownedFile : Bytes := ⟨include_bytes "../Ownership/data/owned.db"⟩

/-- `Ownership/data/ptrmap.db`: auto-vacuum with a pointer-map page and one
freelist trunk. -/
def ptrmapFile : Bytes := ⟨include_bytes "../Ownership/data/ptrmap.db"⟩

def ownedFreelist : Ownership.FreelistClaim :=
  ⟨[51], [53, 58, 64, 65, 66, 59, 33, 35, 37, 36, 38, 40, 39, 41, 44, 42, 43, 45, 47, 46, 48, 34]⟩

def ownedTrees : List Ownership.TreeClaim :=
  [⟨1, []⟩, ⟨2, [7, 8, 9, 15, 19, 23, 28, 31]⟩, ⟨3, [5, 6, 11, 26]⟩,
    ⟨4, [49, 50, 54, 57]⟩]

def ownedChains : List Ownership.ChainClaim :=
  [⟨3, [10]⟩, ⟨3, [24]⟩, ⟨11, [12]⟩, ⟨11, [13]⟩, ⟨11, [14]⟩, ⟨11, [16]⟩, ⟨11, [17]⟩,
    ⟨11, [18]⟩, ⟨11, [20]⟩, ⟨11, [21]⟩, ⟨11, [22]⟩, ⟨26, [25]⟩, ⟨26, [27]⟩, ⟨26, [29]⟩,
    ⟨26, [30]⟩, ⟨26, [32]⟩, ⟨50, [52]⟩, ⟨54, [55]⟩, ⟨57, [56]⟩, ⟨57, [60, 61]⟩, ⟨57, [62, 63]⟩]

def ptrmapFreelist : Ownership.FreelistClaim :=
  ⟨[18], [20, 21, 22, 23, 24, 25, 28, 27, 26, 29, 31, 30, 32, 19]⟩

def ptrmapTrees : List Ownership.TreeClaim :=
  [⟨1, []⟩, ⟨3, [7, 8, 9, 15]⟩, ⟨4, [5, 6, 11]⟩]

def ptrmapChains : List Ownership.ChainClaim :=
  [⟨4, [10]⟩, ⟨11, [12]⟩, ⟨11, [13]⟩, ⟨11, [14]⟩, ⟨11, [16]⟩, ⟨11, [17]⟩]

/-- Mutate the header's freelist-count low byte. The image still parses, but
`File.freelist?` refuses because the traversed freelist length no longer
matches the header count. -/
def badFreelistCount : Bytes :=
  Bytes.ofList ((ownedFile.toList).take 39 ++ [UInt8.ofNat 24] ++ (ownedFile.toList).drop 40)

#guard claimOfBytes? ownedFile == some ownedFreelist
#guard checkBytes ownedFile ownedTrees ownedChains == .valid

-- Reader refusal before an image exists.
#guard checkBytes (Bytes.ofList []) [] [] == .refused .image

-- Reader refusal at the freelist layer, distinct from ownership corruption.
#guard (File.parse? badFreelistCount).isSome
#guard claimOfBytes? badFreelistCount == none
#guard checkBytes badFreelistCount ownedTrees ownedChains == .refused .freelist

-- Concrete ownership corruption after valid freelist evidence exists: a
-- freelist leaf is also claimed by an overflow chain.
#guard checkBytes ownedFile ownedTrees (ownedChains ++ [⟨2, [53]⟩]) ==
  .corrupt [.secondReference 53]

-- Auto-vacuum pointer-map entries remain an unsupported ownership gap even
-- with valid parsed freelist evidence and exact claims.
#guard claimOfBytes? ptrmapFile == some ptrmapFreelist
#guard checkBytes ptrmapFile ptrmapTrees ptrmapChains == .unsupported .pointerMapEntries

end Silmaril.Formats.Sqlite.Integrity.Freelist.Checks
