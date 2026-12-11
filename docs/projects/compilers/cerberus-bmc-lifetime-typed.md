# Pinned typed spine for the lifetime probe

This is a source-side companion to [the installed lifetime capture](cerberus-bmc-lifetime-capture.md).
It observes the selected `read_g` procedure directly from `BmcSSA.run`'s **typed output**, before
`BmcZ3` translation. It does not infer types or child paths from pretty-printed Core.
The separate `$bmc_lifetime_typed` v1 envelope holds the global symbol inventory, reader symbol,
and typed procedure. It retains `Abmc (Abmc_id n)` annotations and admits the positive static
Kill form (`Kill (Static0 t, p)` in generated OCaml) with its actual C type and typed operand.
The existing `$bmc_typed_profile` exporter and decoder do not opt into either extension.

| Node | Path relative to `read_g` | BMC annotation ID |
| --- | --- | ---: |
| Named strong create bind | `[0,0]` | 106 |
| Signed-`int` create | `[0,0,0]` | 107 |
| Local NA store | `[0,0,1,0,1]` | 116 |
| Positive static signed-`int` Kill | `[0,0,1,1,0]` | 209 |
| Strong return-result bind | `[0,1,0]` | 214 |
| Named weak pointer bind inside `bound` | `[0,1,0,0,0]` | 216 |
| `pure(g)` | `[0,1,0,0,0,0]` | 217 |
| Positive signed-`int` NA Load | `[0,1,0,0,0,1]` | 219 |

The local bind, Store operand and Kill operand share the post-SSA symbol key with number 502
(printed `_486`). The global reference has the exported global key with number 483. The weak
pattern and Load operand share the key with number 509 (printed `_490`). The Lean checker
compares symbol keys, not printed names. It rejects moving the Kill check to the Store,
selecting the Load itself instead of its weak parent, and substituting the global key into the
actual Kill node. `Cut.readerAt` uses `BodyRead.loadBody_iff` for the decoded subtree at that
path. `Cut.operands` proves the two lexical evaluations conditional on the successful create
pointer and the reader's bound global pointer; it does not supply either pointer or execute a
memory operation. No `BodyRead.Prepared`, return execution, or initialized-global heap
preservation is claimed.

## Replay

Use the [pinned toolchain](cerberus-bmc-lifetime-capture.md) at
`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`. In a clean disposable Cerberus checkout, apply
`tools/cerberus-bmc/typed-profile-v1.patch` followed by `tools/cerberus-bmc/lifetime-typed-v1.patch`.
The installed VC observer is not required for typed export. After rebuilding the BMC executable
with the pinned dependencies, run from the Silmaril root (use the relative source path below):

```sh
export CERB_INSTALL_PREFIX="$CERBERUS_PIN/_build/install/default"
SILMARIL_BMC_LIFETIME_TYPED="$OUT/lifetime.sexp" \
  "$CERB_INSTALL_PREFIX/bin/cerberus-bmc" --nolibc --bmc=true --bmc-mode=c \
  --bmc_conc=true --bmc_fn=read_g --bmc_max_depth=8 --bmc_all_execs=true \
  --bmc_output_model=true --bmc_debug=6 --bmc-cat="$CERBERUS_PIN/runtime/bmc/rc11.cat" \
  tests/cerberus/fixtures/lifetime-load-kill.c
cmp tests/cerberus/fixtures/lifetime-load-kill-typed-v1.sexp "$OUT/lifetime.sexp"
lake build --no-cache --wfail +tests.cerberus.BmcLifetimeTyped
```

Export SHA-256: `e1aba163684d294080d7f5614c056d5870e07284383a2df98b99e24bd358e577`.
Extension patch SHA-256: `8dc1629c21f4200a29ab4e1f1cb63feb5f0389c5310b33b3928e84889921fda7`.
For the legacy control, replay `tests/cerberus/fixtures/global-reader.c` with
`SILMARIL_BMC_TYPED_PROFILE` (and without `SILMARIL_BMC_LIFETIME_TYPED`), before and after
applying the extension, with the same source path and arguments in both runs. The two
raw control exports in the recorded replay were byte-identical (SHA-256
`fc5856462ef6a19bcc96cb25eea1175f9e0e65283f2664fd44a6b7363209cbc2`). Two opted-in lifetime
exports were also byte-identical. The enabled and unmodified lifetime stdout matched with
only the execution time line excluded.

## Remaining join

The typed capture proves neither installation nor authenticity on its own. In particular,
`Abmc_id` is not the emitted action ID. The next missing evidence is a checked translation
link from these exact typed occurrences through their emitted action IDs to the exact
installed operand and Event ASTs in the same replay. The installed receipt records Load 5 /
Kill 4, but matching names in its trace is not that link. Do not fill the gap with synthetic
HB, an environment built from trace values, or a projected `Prepared` declaration.
