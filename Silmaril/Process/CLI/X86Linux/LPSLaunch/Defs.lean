module

public import Silmaril.Process.CLI.X86Linux
public import Silmaril.Process.LPS.Machines.X86Launch

/-!
# The CLI image of an LPS image

`Image.ofLPS` reads an LPS loaded image (`Process.LPS.Image`, as produced by
`ELFImage.parse`/`loadX86` and launched by `X86Launch.init`) as a `CLI.Image`: the
entry is the LPS entry, and each LPS segment becomes the CLI segment with the same base,
memory size, `"rwx"` permissions (`LPS.Machines.segmentPermissions`) and bytes.

The LPS segment's bytes are already the initialized segment (file bytes, then the
zero-filled BSS: `ELFImage.segment_file_byte`, `segment_bss_byte`), so the CLI
`fileBytes` field here holds the whole initialized segment, not the `p_filesz` prefix.
`Segment.contents` is the same either way when `bytes.length = size` (a
`X86Launch.ValidSnapshot` fact). This conversion is for `X86Linux.Loaded`, which reads only
`contents`; it makes no claim about `p_filesz`, so it is not a `StaticTable` provenance.

The theorems are in `Silmaril.Process.CLI.X86Linux.LPSLaunch.Thms`.
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Process.CLI

/-- The CLI segment of an LPS segment: same base, size, permissions and bytes. -/
def Segment.ofLPS (s : Silmaril.Process.LPS.Segment) : Segment :=
  ⟨s.base, s.size, Silmaril.Process.LPS.Machines.segmentPermissions s, s.bytes⟩

/-- The CLI image of an LPS image: the LPS entry and the converted segments, in order. -/
def Image.ofLPS (img : Silmaril.Process.LPS.Image) : Image :=
  ⟨img.initPc, img.segments.map Segment.ofLPS⟩

/-- A converted segment's region is the LPS loader's region for it. -/
theorem Segment.ofLPS_region (s : Silmaril.Process.LPS.Segment) :
    (Segment.ofLPS s).region = Silmaril.Process.LPS.Machines.segmentRegion s := rfl

end Silmaril.Process.CLI
