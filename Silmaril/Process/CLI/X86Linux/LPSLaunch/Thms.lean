module

public import Silmaril.Process.CLI.X86Linux.LPSLaunch.Defs
import Silmaril.Proofs.Process.CLI.X86Linux.LPSLaunch

/-!
# A valid LPS x86 launch satisfies `CLI.X86Linux.Loaded`

PROVED (standard axioms); the proofs are in
`Silmaril/Proofs/Process/CLI/X86Linux/LPSLaunch.lean`.

Scope: the restricted static LPS path only, i.e. a fixed-address `ET_EXEC` snapshot with no
`PT_INTERP` (`X86Launch.HeaderMatches`), launched by `X86Launch.init` with its minimal SysV
entry block (`X86Launch.entryStack`). The CLI side is the image `Image.ofLPS snapshot.image`.

* `loaded_of_validEntry`: from `X86Launch.ValidEntry isa snapshot en inp`, for any LPS ISA, and
  `snapshot.image.initPc < 2 ^ 64`, the x86 initial state `X86Launch.init x86ExtNative …`
  satisfies `X86Linux.Loaded`. `x86ExtNative`, `x86Wire` and `x86WireDf0RepStosq` inherit
  `x86Ext.init`, so this is their launch state as well. The flag-oracle wrappers keep it as
  their `native` component (`X86FlagOracle`: `init … := ⟨x86ExtNative.init …, 0⟩`). `ValidEntry` is placement and layout validity (segment sizes,
  disjointness, the stack, brk and mmap windows, the entry block's page top, segments below
  the stack reservation), not stack contents or byte reads. Every `Loaded` field is derived
  from it: `image.Mapped`, `rip`, `StackLayout`, the writable stack room and `rdx = 0`.
* `initPc_lt_of_entryFetchable`: the native adapter's entry check implies the entry bound.
* `loaded_of_launched`: every `X86Launch.Launched x86ExtNative snapshot en limit inp c`
  satisfies `X86Linux.Loaded` at `c`, for every stdin.

Not claimed here:
* `LoadedStatic`. `X86Launch.auxiliaryEntries` advertises `(AT_SYSINFO_EHDR, 0)`
  (`X86Launch.no_vdso_advertised`), while `X86Linux.AuxvPinned` requires that tag to be absent.
  This is left as is.
* That a snapshot comes from particular ELF bytes. `ELFImage.loadX86_validSnapshot` supplies
  the snapshot half of `ValidEntry` for a parsed binary. `LPSLaunch.MuslStartup` is one such
  instance.
* Anything about dynamic linking, TLS, signals or Linux's own `create_elf_tables` layout.
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Process.CLI.X86Linux.LPSLaunch

open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines

/-- **A valid LPS launch is a CLI launch**: the x86 initial state of a valid entry satisfies
`X86Linux.Loaded` for the converted image, the launch's `argv`/`envp`, and any stdin. -/
theorem loaded_of_validEntry {isa : UserIsa} {snapshot : X86Launch.Snapshot} {en : ExecEntry}
    {inp : LPS.ProcInput} (valid : X86Launch.ValidEntry isa snapshot en inp)
    (entry : snapshot.image.initPc < 2 ^ 64) (limit : Int) (stdin : Syscall.InputStream) :
    Loaded (Image.ofLPS snapshot.image) ⟨inp.argv, inp.envp, stdin⟩
      (X86Launch.init x86ExtNative snapshot en limit inp).ms.m.core
      (X86Launch.init x86ExtNative snapshot en limit inp).ms.m.memory :=
  Silmaril.Proofs.Process.CLI.X86Linux.LPSLaunch.loaded_of_validEntry valid entry limit stdin

/-- The native adapter's entry check reads the entry through a checked fetch. -/
theorem initPc_lt_of_entryFetchable {segs : List LPS.Segment} {pc : Nat}
    (h : x86ExtNative.entryFetchable segs pc = true) : pc < 2 ^ 64 :=
  Silmaril.Proofs.Process.CLI.X86Linux.LPSLaunch.initPc_lt_of_entryFetchable h

/-- **Every native LPS x86 launch is a CLI launch.** -/
theorem loaded_of_launched {snapshot : X86Launch.Snapshot} {en : ExecEntry} {inp : LPS.ProcInput}
    {limit : Int} {c : Config x86ExtNative}
    (launched : X86Launch.Launched x86ExtNative snapshot en limit inp c)
    (stdin : Syscall.InputStream) :
    Loaded (Image.ofLPS snapshot.image) ⟨inp.argv, inp.envp, stdin⟩ c.ms.m.core c.ms.m.memory :=
  Silmaril.Proofs.Process.CLI.X86Linux.LPSLaunch.loaded_of_launched launched stdin

end Silmaril.Process.CLI.X86Linux.LPSLaunch
