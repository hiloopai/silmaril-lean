# Race-free reader: post-pop tracked VC installation

At [Cerberus `b3e11ea3`][pin], [`MemoryModelCommon.extract_executions`][loop] pushes a solver scope, checks and blocks executions inside it, then pops. At the [caller][vc], the race-free branch flattens `final_state.vcs @ final_state.mem_vcs` in that order, builds `not (and vcs)`, simplifies it and calls `assert_and_track` with a fresh `negated_vcs` constant. The later check operates on the restored base queue plus this tracked assertion, not on the queue containing the enumerator's blockers.

The standalone opt-in [observer patch](../../tools/cerberus-bmc/post-pop-vc-v1.patch) compares every pre-enumeration and post-pop assertion by in-context AST identity and slot. Immediately after the actual `assert_and_track`, before the VC `Solver.check`, it verifies the unchanged prefix and one new slot. It checks that the installed root is either the actual payload or an implication whose operands are the actual tracker and payload, and records which case occurred. It also retains the ordered VC inputs in the two source families, the constructed conjunction and negation, simplified payload and tracker. The observer issues no checks and does not alter the query or interpret the operands of a lifetime condition. It refuses a run without concurrent all-executions extraction.

## Observed writable-global reader

On the [existing fixture](../../tests/cerberus/fixtures/global-reader-branch.c), the two snapshots were identical at all **1,315** slots. The actual installed assertion was a **tracking implication** appended at zero-based slot **1,315**, yielding 1,316 assertions. The source-family inventory was **25 body VCs and 0 memory VCs**. The ordinary output reported one consistent execution returning 23, zero reported races, and `No errors found. :)` after checking VCs. A run with the observer disabled produced the same reported values and byte-identical DOT; an opt-in run with all-executions disabled rejected without emitting a sidecar.

This is runtime evidence for the queue and installation boundary, not Lean validation of a VC. The sidecar uses in-context AST IDs plus printed expressions for diagnosis; those IDs are not portable across runs. A checked receipt still needs typed DAG references, joins to the actual queue/install objects, and evidence for the solver status or the relevant model. Neither this sidecar nor the [enumeration receipt](cerberus-bmc-enumerator.md) is a proof of UNSAT, an interpretation of the 25 VC operands, or evidence of complete enumeration.

## Reproduce

Use the [pinned build recipe](cerberus-bmc-upstream-global-reader.md#reproduce), applying `post-pop-vc-v1.patch` in the detached upstream checkout before building. No other overlay is required. With `checkout` set to the absolute checkout path, run from a fresh output directory:

```sh
export CERB_INSTALL_PREFIX="$checkout/_build/install/default"
export SILMARIL_BMC_POST_POP_VC_V1="$PWD/post-pop-vc.sexp"
"$CERB_INSTALL_PREFIX/bin/cerberus-bmc" --nolibc --bmc=true --bmc-mode=c \
  --bmc_seq=false --bmc_conc=true --bmc_fn=read_g --bmc_max_depth=3 \
  --bmc_all_execs=true --bmc_output_model=true --bmc_debug=6 \
  --bmc-cat="$checkout/runtime/bmc/rc11.cat" /path/to/global-reader-branch.c
```

Observed SHA-256: patch `6948c8914e3d8b789e4d922418140a63c8f010fa34d729553c7c75a86474206a`; sidecar `d6425b195dab9dfb498f2ed275a67d7194b078ae10404064b3d2cef2e67adc74`; input `6da70ae0d28ff79352ab68a631ef4e9d7bf664b79e2af8dcd9f8f52c9b79ab1b`. Sidecar bytes are not a cross-run reproducibility contract.

[pin]: https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a
[loop]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L1150-L1203
[vc]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc.ml#L410-L457
