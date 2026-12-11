# Pinned typed Core capture for the singleton global reader

This is an opt-in source **capture and check** for `int g = 17; int read_g(void) { return g; }`. The input is [global-reader.c](../../../tests/cerberus/fixtures/global-reader.c). It does not infer Core types from C or pretty output, and is not a source-translation or upstream startup theorem.

## Export point and wire boundary

At Cerberus [`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a), [`backend/bmc/main.ml:204–210`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/main.ml#L204-L210) sends elaborated Core into `Bmc.bmc`. [`backend/bmc/bmc.ml:519–534`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc.ml#L519-L534) obtains `Result typed_core` from the Core typechecker before optional sequentialisation and `bmc_file`. [`core_typing_aux.lem:222–231`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/frontend/model/core_typing_aux.lem#L222-L231) constructs `Pexpr annot bTy …`; its `export_pexpr` is a typechecker materialisation step, not a serializer. The stock `--ast` option accepts Cabs/Ail, not Core; `--pp=core` is diagnostic text only.

The [corpus README](../../../benchmarks/cerberus-elaboration/oracle/README.md#how-they-were-produced) describes a separately linked tagged exporter, run with Core typechecking disabled. Its source/build target is not present in the corpus or pinned BMC checkout. The legacy `Codec.pexpr` decodes a `Unit` middle field and `Codec.Document.file` has type `Core.File M Unit Unit`. Neither a legacy decode nor filling in missing slots is evidence of typed source import. This bridge uses a small [new patch](../../../tools/cerberus-bmc/typed-profile-v1.patch) at `Result typed_core`, enabled only via `SILMARIL_BMC_TYPED_PROFILE`.

| Wire component | Typed profile v1 |
| --- | --- |
| Envelope | `$bmc_typed_profile 1` and exact commit, not `$document`. Explicit profile projection, not a complete runtime file. |
| `Pexpr` | Middle slot is the upstream `BaseType` at **every** pure expression, including nested conversion and fallback nodes. `($unit)` there is rejected. Action and `Erun` dynamic payloads remain `($unit)` in the admitted `unit typed_file`. |
| Declarations and links | Complete singleton `GlobalDef`, complete zero-parameter `Proc`, actual `funinfo`, both ordered external linkage entries, and the genuine typed `conv_loaded_int` declaration. The global is `SD_ObjectAddress "g"` ID `483`, not `SD_Id "g"`; `read_g` has ID `484`. All symbol occurrences preserve the digest, number and description. Joins use keys, not display names. |
| Scope restrictions | Export rejects a non-library entry, non-normal convention, extra global or user function/metadata declarations, nonempty tag/loop/visible-object maps, and unsupported constructors. The chosen stdlib entry is a deliberate projection of the larger runtime, not an assertion that other stdlib and implementation entries are absent. Integer literals must equal the concrete provenance-free integer constructor before emitting `$iv`. |
| Locations and annotations | Rich `$typed_loc_*` nodes retain the source and preprocessor coordinates plus cursor for admitted single-region locations. Multi-region locations are rejected. The Lean projection converts these into the port's source endpoint locations; it retains the original wire tree, so the original cursor and lexing positions are not inferred or discarded from the capture. Annotation lists keep order and payloads. The location projection is not an equivalence of upstream cursor diagnostics. |

`TypedProfile.decode` uses the shared tagged parser, checks canonical spelling, the version/pin, bounded size and traversal depth, and the v1 tag set. It uses existing leaf codecs but decodes the admitted typed spine directly. It validates the distinct declaration keys and ordered linkage rows before constructing maps, then requires both existing selectors. The returned certificate retains their success equations. Legacy Raw codecs and digests are unchanged.

## Reproduce and replay

Use a clean checkout of the exact upstream pin. Apply the patch and build using the [upstream differential environment](cerberus-bmc-upstream-global-reader.md): OCaml 4.14.1, Dune 3.23.1, Lem 2026-05-01, opam Z3 4.13.3. For example, from the upstream checkout with the pinned opam switch active:

```sh
git apply /path/to/silmaril-lean/tools/cerberus-bmc/typed-profile-v1.patch
make PROFILE=release cerberus-bmc
```

Then from Silmaril:

```sh
lake build --no-cache --wfail +tests.cerberus.BmcTypedProfile \
  +Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.Thms
OUT=/path/to/new/capture-directory
tools/cerberus-bmc/capture-typed-profile.sh /path/to/patched/cerberus "$OUT"
lake env lean -DwarningAsError=true -DautoImplicit=false --run \
  tools/cerberus-bmc/CheckTypedProfile.lean "$OUT/typed.sexp" \
  benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz
```

The runner checks the patch/pin and copies the fixture as relative `global-reader.c` with relative `CERB_INSTALL_PREFIX=./install` so source and library paths are reproducible without rewriting AST data. It checks the generated capture byte-for-byte against the committed fixture and records command and hashes. An extra-global control produces no capture. The [Lean tests](../../../tests/cerberus/BmcTypedProfile.lean) reject altered version, erased and wrong pure-expression types, unknown annotation, legacy location, wrong reader key, and duplicate linkage key.

The replay uses the captured declaration data in `Allocate.prepare`, not the earlier hand-assembled typed fixture. It separately checks the pinned `cast-narrow` runtime document at the retained converter key, runs `Initializer.execute`, and runs the selected reader in the resulting memory. Replay observes `Create; Store; Load` and `Specified(17)` at locally derived allocation `(6,104)`. An optional trailing `CVC5 REQUEST_FILE` pair requests and revalidates the staged model. Pinned cvc5 1.4.2 revalidated 340 values and 365 assertions and agreed on read `17`. This is not a proof that the runtime is a whole-file erasure of the typed snapshot, that the local address equals upstream's, or that arbitrary source files are admitted.

| Artifact | SHA-256 |
| --- | --- |
| `global-reader.c` | `9e8855dcc402dca6e8448441b2df2e6c7db3a8982997309c5c9029b35313e5e7` |
| Export patch | `7cf2d3ce6ac8514286607ea3a38f90d633de5395c4dc355d1b3910f2bb189dcb` |
| [Typed capture](../../../tests/cerberus/fixtures/global-reader-typed-v1.sexp) | `2a75763377aab0bcf691b67d296d422466a099b4d5c7b631c9e2cf3acf7ce8cc` |
| Generic upstream DOT, byte-identical to the unmodified comparison | `30b28c9bceb5637f9f119182d3d9f9fabf83d7323d3f091d0d8972c15b5fc09f` |
| Staged typed request with values | `6c186b706775cccaa400a8e7c84568b5de6413cc8986c6d09d4b28cfbb56752b` |
