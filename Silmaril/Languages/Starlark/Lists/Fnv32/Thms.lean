module

public import Silmaril.Languages.Starlark.Lists.Fnv32.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.Fnv32

public section

namespace Silmaril.Languages.Starlark.Lists.Fnv32

/-- The machine-word fold follows the explicit modulo-2^32 recurrence. -/
theorem word_toNat (bytes : ByteArray) : (word bytes).toNat = residue bytes.data.toList :=
  Proofs.Languages.Starlark.Lists.Fnv32.word_toNat bytes

end Silmaril.Languages.Starlark.Lists.Fnv32
