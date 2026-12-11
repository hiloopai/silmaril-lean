module

import Silmaril.Formats.Sqlite.File.Freelist.Paged.Profiles

namespace Silmaril.Formats.Sqlite.File

-- A missing page or a prefix mislabeled as a storage page cannot witness
-- a trunk, even if every active word fits within the returned bytes.
example (h : Header) (count n : Nat) (read : PageRead) (t : FreelistTrunk)
    (missing : read n = none) : ¬FreelistTrunk.OnPages h count read n t := by
  simp [FreelistTrunk.OnPages, missing]

example (h : Header) (count n : Nat) (read : PageRead) (t : FreelistTrunk)
    (bs : List UInt8) (got : read n = some bs) (wrong : bs.length ≠ h.pageSize) :
    ¬FreelistTrunk.OnPages h count read n t := by
  simp [FreelistTrunk.OnPages, got, wrong]

-- Projection to membership loses the distinction between the two roles.
example : (⟨[2], [3]⟩ : Freelist).members = (⟨[3], [2]⟩ : Freelist).members := by
  ext p
  simp [Freelist.members, Freelist.pages, or_comm]

end Silmaril.Formats.Sqlite.File
