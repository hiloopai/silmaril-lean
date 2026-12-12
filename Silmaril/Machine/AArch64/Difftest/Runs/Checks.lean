module

public import Silmaril.Machine.AArch64.Difftest.Runs.Defs
public meta import Silmaril.Machine.AArch64.Difftest.Runs.Defs

/-!
# AArch64 native fixture runs: checks of the replay

Compiled evaluations (`#guard`) of `Silmaril.Machine.AArch64.Difftest.Runs.Defs` on the
native run file. They are tests, not proofs: no theorem depends on them.
-/

namespace Silmaril.Machine.AArch64.Difftest.Runs

/-! The header: the file is the native run of the same harness as the native vector file, on
an Apple CPU, with the layout the replay assumes. -/

#guard (header raw).lookup "format" = some "runs-1"
#guard (header raw).lookup "oracle" = some "native"
#guard ((header raw).lookup "self-check").any (·.startsWith "ok")
#guard (header raw).lookup "runs" = some "34"
-- MIDR_EL1, as for the native vector file (`Silmaril.Machine.AArch64.Difftest.Checks`).
#guard ((header raw).lookup "cpu").any (·.startsWith "0x00000000610")
#guard (header raw).lookup "layout" = some layoutLine
#guard ((header raw).lookup "sha256 harness").isSome ∧
  (header raw).lookup "sha256 harness" = (header Difftest.raw).lookup "sha256 harness"

/-! The verdicts. The report is computed once, in one `#guard`: every line is a run, no line
breaks the harness rule, the ids are those of `runs.txt` in its order, the only `differ` runs
are the explained ones, no run is without a claim, every CPU line holds its `expect` line,
all 34 runs agree, and the fault runs are the four `strlen-fault-*` runs. If it fails,
`#eval report raw runsRaw` shows the whole report. -/

#guard
  let r := report raw runsRaw
  r.unparsed = [] ∧ r.harness = [] ∧
  r.ids = runIds runsRaw ∧
  r.differ = explainedRuns.map (fun (i, d, _) => (i, d)) ∧
  r.noClaim = [] ∧ r.expectFailures = [] ∧
  r.agree = 34 ∧ r.faults = faultRunIds

end Silmaril.Machine.AArch64.Difftest.Runs
