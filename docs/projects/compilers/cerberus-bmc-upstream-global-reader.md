# Cerberus BMC: pinned global-reader executable comparison

This is a differential observation for [`int g = 17; int read_g(void) { return g; }`](../../../tests/cerberus/fixtures/global-reader.c), not a C-to-typed-Core theorem or an equivalence of the two checkers. The executable is unmodified [Cerberus `b3e11ea334e85359907d4abf9194f0e7fedc6c6a`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a), reporting `git-b3e11ea`. Passing the pin's `runtime/bmc/rc11.cat` via `--bmc-cat` is required: without it the CLI selects the separate legacy RC11 memory model.

## What was observed

| Observable | Upstream C executable | Lean checked fixture |
| --- | --- | --- |
| Initial write | Debug pre-exec `Store(0,-1,NA,…)` with `unspecified_Int` | ID `20`, initial unspecified NA store |
| Ordinary write and read | IDs `1`, `2`, both thread `0`; DOT `Wna` and `Rna` at the same printed location, both `17` | IDs `21`, `22`, both thread `4`; NA store and load with checked same location, read `17` |
| Pre-exec PO and visible `sb` | Debug PO `(1,2)`; DOT `sb` from `n1` to `n2` | `[(21,22)]` |
| Visible RF | DOT `rf` from `n1` to `n2` | `[(21,22)]` |
| Value and status | `Return values: (specified_Int 17)`, one consistent execution reported, zero reported race executions, `No errors found. :)` after the VC check; exit `0` | One checked SAT model, 340 acquired values and 365 assertions revalidated in Lean; cached extraction has `raceFree = true`. Lean reads the load cell, not a C return transition and not an enumeration of all executions. |

The explicit action map is **`0 ↦ 20`, `1 ↦ 21`, `2 ↦ 22`**, based on the distinct initial-write, ordinary-write and load roles; ordinary thread `0 ↦ 4`. We compare the named DOT edges, not an entire graph or a solver valuation. In particular, the upstream DOT omits the initial action; it does not check Lean's initial coherence blocker. We do not equate address numerals, absence of an edge in the rendering with an empty raw relation, or the upstream VC verdict with Lean's ordinary CAT checks. Z3 4.13.3 printed a warning about the unknown `model_compress` option; stderr was preserved and the bounded run completed.

**First unmatched source-to-Core step:** the executable's typed printout has the weak global-pointer sequence and one load **inside** `bound`, under an outer strong result binding, then `run ret_…(conv_loaded_int(…, result))` and the saved return continuation. `BodyRead.select` requires the weak pointer-binding sequence as the entire procedure body. The return wrapper in the actual C translation is therefore already outside that input shape, even though the memory-action observations above match. The Lean side uses its separately assembled typed fixture and supplied layout/conversion observation, not a re-import of this typed output. No source, allocator/PNVI, diagnostics, UB, or external-checker equivalence follows. See the [wrapper follow-up](cerberus-bmc-global-reader-wrapper.md) for the typed excerpt and checked reduction, including the captured runtime conversion on representable signed ints.

## Reproduce

Build the pinned upstream tree outside Silmaril. The run used Debian 13 x86-64, GCC 14.2.0, opam 2.3.0, OCaml 4.14.1, Dune 3.23.1, Lem `2026-05-01`, Angstrom 0.16.1, Zarith 1.14 and Z3 4.13.3. With `build-essential libgmp-dev cmake m4 pkg-config python3 opam` installed:

```sh
git clone https://github.com/rems-project/cerberus.git cerberus-pin
cd cerberus-pin
git checkout --detach b3e11ea334e95359907d4abf9194f0e7fedc6c6a
opam init --bare --no-setup --disable-sandboxing -y   # fresh opam root, in an isolated build environment
opam switch create cerberus-4.14.1 ocaml-base-compiler.4.14.1 -y
eval "$(opam env --switch=cerberus-4.14.1)"
opam install -y z3.4.13.3 dune.3.23.1 lem.2026-05-01 angstrom.0.16.1 zarith.1.14
opam install -y --deps-only ./cerberus-lib.opam ./cerberus-bmc.opam
make PROFILE=release cerberus-bmc
```

The recorded run used the source-built opam `z3.4.13.3`; `ldd` resolved `libz3.so` to the opam switch's `lib/stublibs` directory.

From the Silmaril root, with a fresh output directory:

```sh
tools/cerberus-bmc/check-upstream-global.sh /path/to/cerberus-pin /tmp/global-diff
lake build --no-cache --wfail +Silmaril.Logic.Smt.Exchange.Tests +tests.cerberus.BmcGlobalScalarInit
lake env lean -DwarningAsError=true -DautoImplicit=false --run tools/cerberus-bmc/CheckStagedGlobal.lean \
  /path/to/cvc5 /tmp/global-diff/lean
```

The upstream runner sets `CERB_INSTALL_PREFIX` to `_build/install/default`. It records the version, command, input and output hashes, stdout/stderr and DOT. The command uses `--nolibc --bmc=true --bmc-mode=c --bmc_conc=true --bmc_fn=read_g --bmc_max_depth=3 --bmc_all_execs=true --bmc_output_model=true --bmc_debug=6 --bmc-cat=<pin>/runtime/bmc/rc11.cat` and a 45-second timeout. Its stdout/graph checks are fixture-specific, not an upstream parser API. The Lean runner uses [pinned cvc5 1.4.2](../../../tests/alethe/cvc5-1.4.2/receipt.json), checks literal and full generic view from the same independently validated model, and separately observes solver UNSAT after adding `global_read ≠ 17` (not a checked proof).

Recorded SHA-256: C fixture `9e8855dcc402dca6e8448441b2df2e6c7db3a8982997309c5c9029b35313e5e7`; CAT model `c303e6c95d9c12c685bc8fa40866c03b2efe2e66547091d58eb3048a83d14a1b`; executable `2082f1af46b3399c26bdec4f614b0cbd30f5e9b856fa3c433524b610c1f71334`; linked `libz3.so` `525e25b7438331ff3fbc648a9610185f960852e54172bf81f2a8968fbf74bb0f`; `graph_0.dot` `30b28c9bceb5637f9f119182d3d9f9fabf83d7323d3f091d0d8972c15b5fc09f`. The raw logs and binaries are not library inputs. Neither runner is part of default Lean checks.
