# SQLite datetime native reference

Run the checked-in probe from a Linux x86-64 checkout.

```sh
bash tests/formats/sqlite-datetime/run.sh
```

The runner verifies the C source and header against the repository's [corpus
hashes](../../../corpus/sqlite/upstream.sha256), builds in a scratch directory,
and diffs the result against [expected.txt](expected.txt). The probe also checks
the runtime source ID and the sizes of its integer, floating-point and time
types. The rule set and build flags are in [run.sh](run.sh). The reference
transcript uses Debian GCC 14.2.0-19 and glibc 2.41-12+deb13u4 on Linux x86-64
SysV LP64 with signed 64-bit `time_t` and IEEE binary64. The compiler defaults
to GCC, with `CC` available for repeating the check on another build profile.

The fixtures use two clock methods on an in-memory VFS wrapper. A scripted
local-time callback derives its calendar fields from Unix seconds via
`gmtime_r`. The runner fixes `LC_ALL=C` and `TZ=UTC0`, and the probe consumes
neither the host clock nor installed timezone history for these rows. It emits
typed SQL results, error phases and diagnostic messages, and ordered Unix
seconds requested by the local-time conversions. Test-control hooks are
available in this reference build.

The [source and coverage inventory](../../../docs/projects/sqlite-datetime.md)
records the upstream cases, the missing coverage and the planned Lean module
owners. When an implementation adds a datetime case, link that implementation's
conformance note to the applicable coverage row and the matching native case.
Extend the probe and expected transcript together when a new native observation
is needed. Keep provider-dependent cases explicitly pinned in their own fixture.
