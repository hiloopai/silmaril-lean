# LeanTheory Life proof sources

This package contains the source import closure of
`LeanTheory.Theory.Life.Computation` and `LeanTheory.Sanity.Life` from
[LeanTheory (Siddhartha Gadgil and contributors)](https://github.com/siddhartha-gadgil/GameOfLife/tree/72c23d179c936f45f9674613b8604dc171f5de83).
The files retain their Apache-2.0 notices.

The port to Lean nightly-2026-11-05 uses the matching downstream Mathlib
snapshot `569134c2fc750d92baa85d50cd925a7e20a93dd2`. It marks seven proof-only
set-valued footprints noncomputable and states one local separation helper
using an explicit predicate for Mathlib's current `Set` representation.
The port preserves the upstream theorem and certificate sources and adds
no linter suppressions.

Build with `lake build --wfail` using the included toolchain and lockfile.
