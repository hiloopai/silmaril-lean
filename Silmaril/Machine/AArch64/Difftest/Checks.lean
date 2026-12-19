module

public import Silmaril.Machine.AArch64.Difftest.Defs
public meta import Silmaril.Machine.AArch64.Difftest.Defs

/-!
# AArch64 native vectors: checks of the replay

Compiled evaluations (`#guard`) of `Silmaril.Machine.AArch64.Difftest.Defs` on the native
vector file. They are tests, not proofs: no theorem depends on them.
-/

namespace Silmaril.Machine.AArch64.Difftest

/-! The header: the file is the native run of this harness on an Apple CPU, with the layout
the replay assumes. -/

#guard (header raw).lookup "format" = some "1"
#guard (header raw).lookup "oracle" = some "native"
#guard ((header raw).lookup "self-check").any (·.startsWith "ok")
#guard (header raw).lookup "cases" = some "301"
#guard (header raw).lookup "sha256 harness" =
  some "ea7439f2858c36b51c3ae693c7570ac6e8032792dc3c93705e48525add539c08"
-- MIDR_EL1, whose bits 31:24 are the implementer (Arm ARM D24.2.136): 0x61, which Linux names
-- `ARM_CPU_IMP_APPLE` (arch/arm64/include/asm/cputype.h); the Arm ARM's table omits it. The
-- prefix also pins the variant, bits 23:20, as 0.
#guard ((header raw).lookup "cpu").any (·.startsWith "0x00000000610")
#guard (header raw).lookup "layout" = some layoutLine

/-! The verdicts. The report is computed once, in one `#guard`: every line is a vector, no
line breaks the harness rule, the ids are those of `cases.txt` in its order, the only
`differ` lines are the explained ones, and the `noClaim` lines and the number of `agree`
lines are as pinned. If it fails, `#eval report raw` shows the whole report. -/

#guard
  let r := report raw
  r.unparsed = [] ∧ r.harness = [] ∧
  r.ids = caseIds casesRaw ∧
  r.differ = explained.map (fun (i, d, _) => (i, d)) ∧
  r.noClaim = expectedNoClaim ∧
  r.agree = expectedAgree

end Silmaril.Machine.AArch64.Difftest
