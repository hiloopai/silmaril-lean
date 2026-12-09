module

public import Silmaril.Process.CLI.X86Linux.LPSLaunch.Thms
public import Silmaril.Process.LPS.Machines.X86MuslStartup

/-!
# A parsed binary instance of `LPSLaunch.loaded_of_validEntry`

The pinned static-musl executable of `Process.LPS.Machines.X86MuslStartup` is parsed from
its exact repository bytes by the checked loader (`X86MuslStartup.loaded`:
`ELFImage.loadX86 (x86WireDf0RepStosq platform) file = some snapshot`). Its concrete launch
(`X86MuslStartup.entry`, `X86MuslStartup.input`) satisfies `ValidEntry`
(`X86MuslStartup.entry_valid`, whose snapshot half is `loadX86_validSnapshot`). The theorem below
shows the hypotheses of `loaded_of_validEntry` are met by a real parsed binary, not only by a
constructed fixture, and that the resulting launch state satisfies `X86Linux.Loaded`.
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Process.CLI.X86Linux.LPSLaunch

open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines

/-- The parsed musl binary loads, and its launch state under the Wire+REP STOSQ adapter
satisfies `X86Linux.Loaded` for argv `["checksum"]`, an empty environment and any stdin. -/
theorem muslStartup_loaded (platform : Silmaril.X86.Ext.Wire.Platform)
    (stdin : Syscall.InputStream) :
    ELFImage.loadX86 (x86WireDf0RepStosq platform) X86MuslStartup.file =
        some X86MuslStartup.snapshot ∧
      Loaded (Image.ofLPS X86MuslStartup.snapshot.image)
        ⟨X86MuslStartup.input.argv, X86MuslStartup.input.envp, stdin⟩
        (X86MuslStartup.initial platform).ms.m.core
        (X86MuslStartup.initial platform).ms.m.memory :=
  ⟨X86MuslStartup.loaded platform,
    loaded_of_validEntry (X86MuslStartup.entry_valid platform)
      (by rw [X86MuslStartup.entry_address]; decide) sourceAllocLimit stdin⟩

end Silmaril.Process.CLI.X86Linux.LPSLaunch
