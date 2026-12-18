module

public import Silmaril.Formats.ELF.Link.Thms

/-! # Static ELF section linking (header)

Compatibility header for `Silmaril.Formats.ELF.Link`. Re-exporting its
theorem header preserves `applyPatch_size` here alongside the linker API.
The static linker uses an explicit
`Layout`, strong/local/absolute `resolveSymbol`, `resolveRelocations`, the
`Relocator` callback, `applyPatch`, `linkSection` and `link`. Relocatable objects
come from the public certified reader `Silmaril.Formats.ELF.Object`
(`readObject`). The output is a list of placed sections.

Profile (explicit rejections, never silent acceptance): no archives, weak,
COMMON, COMDAT, TLS, interposition or dynamic linking; every nonempty allocated
section must be placed exactly once, aligned and pairwise disjoint.

New definitions here are only vocabulary for the theorems in
`Silmaril.Machine.Link.Thms`.
-/

@[expose] public section

namespace Silmaril.Machine.Link

open Silmaril.Formats.ELF Silmaril.Formats.ELF.Link

/-- Section offset `i` is overwritten by `patch`. -/
def Covers (patch : Patch) (i : Nat) : Prop :=
  patch.offset ≤ i ∧ i < patch.offset + patch.bytes.size

instance (patch : Patch) (i : Nat) : Decidable (Covers patch i) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Silmaril.Machine.Link
