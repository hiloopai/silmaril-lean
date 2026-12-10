# SQLite 3.54.1 standalone Morton coding

For dimension `n`, axis `i` owns position `i + n*k` for its least-significant
first binary digit `k`. Its width is `63 / n + (if i < 63 % n then 1 else 0)`,
with integer division. The SQL profile admits `2 ≤ n ≤ 24`. Each coordinate
is in `[0, 2^width)` and each code is in `[0, 2^63)`, so the code fits in a
nonnegative SQL INTEGER. The Lean definitions use `Fin n` for axes
and `BitVec` for these bounds. The theorems show that a digit fits
exactly when its position is inside the bit budget, characterize the digits
of both operations, and prove both roundtrips and encoder injectivity. They
hold for any bit budget and positive dimension, including `sqlBits = 63`
under `SqlDimension`. [Definitions][defs] · [Theorems][thms]

At `n = 2`, axes 0 and 1 have widths 32 and 31. Their last digits land at
positions 62 and 61. At `n = 24`, axes 0–14 have width 3 and axes 15–23 have
width 2. Digit 2 of axis 14 lands at position 62. Digit 2 of axis 15 would
land at position 63 and exceeds the budget. The Lean tests check
these boundaries, concrete numeric codes, and the audited axioms. [Lean tests][tests]

## Pinned native replay

Run from the repository root on Linux x86-64 with Python 3.10 or newer,
Git, a C compiler (`CC` defaults to `cc`), and network access to SQLite and
GitHub. Replayed on Debian 13 with GCC 14.2.0 and Python 3.13.5.

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Zorder.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Formats/Sqlite/Zorder/Tests.lean
python3 -I tools/sqlite-zorder-native/check.py
```

The fixture verifies the `version-3.54.1` mirror tag at Git
`57520227c95396ce39ba6ecaac8d475b78dd3964`, the Fossil manifest and its
`zorder.c` file card, and byte equality with the pinned Git mirror source.
It verifies the SHA3-256 of the canonical source, amalgamation, Autoconf,
and Linux tools archives before using their contents. It builds
an amalgamation shell and a separate `zorder.so` against the verified
`sqlite3.h` and `sqlite3ext.h` in a fresh temporary directory. Both the built
shell and the official Linux x64 shell must report the runtime source ID
below. [Fixture][fixture] · [Release inputs][inventory]

```text
2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76
```

The replay tests absence of both SQL functions in fresh connections, then
loads `zorder.so` with `.load ./zorder.so sqlite3_zorder_init`. It checks an
integer result, expected bit patterns and both roundtrips at every SQL
profile dimension, using every single-bit code, zero, the maximum code and
two alternating masks. It checks exact SQLite 3.54.1 SQL errors for encoder
and decoder arity, decoder dimension and axis bounds, and encoder overflow
at the uneven widths above. The encoder arity check preserves the release's
literal `arguments4` spelling. The release observations concern upstream
archives and the two replayed shells.

The proofs cover bounded nonnegative integer inputs. SQL coercion, negative
values, and C implementation correctness are outside their scope. The
native SQL observations cover the fixture's inputs and platform.

[defs]: ../../../Silmaril/Formats/Sqlite/Zorder/Defs.lean
[thms]: ../../../Silmaril/Formats/Sqlite/Zorder/Thms.lean
[tests]: ../../../Silmaril/Formats/Sqlite/Zorder/Tests.lean
[fixture]: ../../../tools/sqlite-zorder-native/check.py
[inventory]: sqlite-spatial.md#release-and-build-inputs
