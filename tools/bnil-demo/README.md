# BNIL projection demo

Run from the repository root with the toolchain pinned in `lean-toolchain` already installed.

```bash
./tools/bnil-demo/run.sh
```

The isolated Lake package builds with `autoImplicit = false` and warnings as errors. The default command uses Bash and the pinned Lean/Lake distribution. It runs offline and needs no external interpreters, package downloads, or Python.

1. **SQLite varint lifts.** Verify both SHA-256 pins in the bundled manifest and import the original Binary Ninja JSON. Run 37 trials per tier using BNIL, Sail IR, and the VeIR LLVM-dialect CFG. Compare all returns, initialized and uninitialized bytes, and ordered memory events. Check decoded values, exact encoder write bounds, decoder reads, and the independent `VarintLen` result at the nine-byte encoding boundary.
2. **Edge cases and traps.** Exercise clamped shifts, mixed endianness, casts, simultaneous phis, lazy selection, and calls. A raw unguarded shift must report LLVM UB. BNIL and Sail have unbounded traces. The capacity case checks that a bounded observation rejects their result and that VeIR traps while retaining the accepted trace prefix.
3. **Emitted text.** Print the actual Sail overshift branch and the LLVM comparison, safe-count selection, shift, and result selection from the IR used in section 2.
4. **Lean proofs.** Check the Sail and VeIR end-to-end theorem signatures and print their axiom dependencies. The VeIR checks cover exact successful returns, snapshots and tagged traces, plus the application-trap wire on semantic errors and trace overflow. The audit fails for dependencies outside `propext`, `Classical.choice`, and `Quot.sound`.

The default execution checks the in-process target models. To also run the installed external Sail and VeIR tools through the original replay harness, use:

```bash
./tools/bnil-demo/run.sh --external
```

See [the external replay prerequisites](../bnil-varint/README.md). `SAIL_BIN` and `VEIR_BIN` may select the installed executables.
