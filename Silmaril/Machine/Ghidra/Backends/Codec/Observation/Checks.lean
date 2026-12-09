module

import Silmaril.Machine.Ghidra.Backends.Codec.Observation.Thms
meta import Silmaril.Machine.Ghidra.Backends.Codec.Observation.Defs
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

namespace Silmaril.Machine.Ghidra.Backends.Codec.Observation

open Varint.Codec

#guard replace? maskBytes (rawMask 23) == some (savedMask 23)
#guard (replace? [0x80, 0x64, 0x24, 0xf6, 0xff] (rawMask 59)).isNone
#guard (replace? maskBytes (savedMask 59)).isNone
#guard (replace? maskBytes { rawMask 59 with size := 4 }).isNone
#guard validate savedCode matches .ok ()
#guard decode savedCode matches .error .profileMismatch

run_cmd do
  for name in [``replace_iff, ``address_eq, ``store_read, ``mask_outcomes,
      ``mask_step, ``raw_ne_saved, ``projected_eq, ``graph_projected, ``projected_invoke,
      ``same_frames, ``fault_iff, ``event_gap, ``get_intact] do
    let used ← Lean.collectAxioms name
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    Lean.logInfo m!"{name} depends on {used}"

end Silmaril.Machine.Ghidra.Backends.Codec.Observation
