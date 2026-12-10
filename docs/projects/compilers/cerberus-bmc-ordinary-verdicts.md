# The pinned reader's installed ordinary RC11 verdicts

`Admission.OrdinaryVerdicts.check` is a grouped receipt checker for function
484, iteration 0 of the pinned global-reader branch. Its conclusion is about
supplied receipt data; it is not a proof of capture authenticity. No solver
assertion, memory-model rule, or enumeration blocker is changed.

| Family | GenericModel slots | Checked operands |
| --- | --- | --- |
| `coh` | 408–413 | Six guarded diagonals of CAT `hb ; eco` |
| `atomic1` | 402–407 | Six guarded `eco` diagonals |
| `atomic2` | 396–401 | Six guarded diagonals of `fr ; mo`, including pivot guards |
| `sc` | 360–395 | Complete guarded `psc` implications, typed `sc!185` endpoints |
| `sb_rf` | 324–359 | Complete guarded `sb \| rf` implications, typed `sb_rf!184` endpoints |

The replay also checks all 108 `psc`, `psc_base`, and `psc_f` defining equations.
The SC cut is deliberately limited to active loads/stores with observed `NA`
order. `psc_f` has a literal-false RHS, and `psc_base` has two live-pivot
compositions and literal-false direct SC alternatives. The checker compares
both observed sides of these equations to false and checks every SC antecedent
is false. It does not certify general SC lowering or compare the internal
`scb` matrix. The separately constructed local candidate also passes the
empty active SC/fence check; the regression changes one active event to `F`
and rejects it.

Each sidecar row names its CAT-tree reference and GenericModel, memory and
pre-block solver slots. The index verifier checks complete unique family and
endpoint coverage, typed operand shape and identity, and the actual queue
slot via the enumerator. The observer compares live Z3 AST identity at the
point of capture. Root and operand readouts use `Model.eval ... false` before
any completion check; the observer does not complete missing values. All six
SC clocks are unassigned, which is allowed because no SC edge is live. The
`sb_rf` rank is taken from the installed clock observations, not a CO clock
or the independently chosen local rank. The checked endpoints agree with one
partial rank and every live edge increases it. `installedNoThinAir` proves
acyclicity of this guarded installed operand matrix by induction on paths.

The verifier restricts only the CAT indices to reuse the existing admission,
HB and ECO checks, leaving the model iteration and ordinal namespace intact.
The full sidecar is separate from the ordinary admission table: folding its
trees into the latter would exceed the existing typed table cap. Controls
reject a dropped diagonal, a wrong solver ordinal or tree reference, and a
missing live clock. See `tests/cerberus/BmcOperationalComparison.lean`.

## Replay

After the patches for `--eco-coherence` in the [CAT source runbook](cerberus-bmc-cat-source.md),
apply `tools/cerberus-bmc/ordinary-verdicts-v1.patch` to the pinned Cerberus
checkout and rebuild the same BMC executable. Run:

```sh
tools/cerberus-bmc/capture-typed-profile.sh --ordinary-verdicts PATCHED_CHECKOUT NEW_OUTPUT_DIRECTORY
lake env lean -DwarningAsError=true tests/cerberus/BmcOperationalComparison.lean
```

The wrapper compares all co-captured fixtures byte-for-byte. The CAT receipt
SHA-256 is `7e5a6229012bedd0e31f005b55a6fe8dc3cefc81b46280e74db4690953b1135a`;
the strict readout SHA-256 is `77f2875487b1b5d4a4275e8bdab1d6008e6310674362dcf9854f35c068ca11a8`.

## Transport to the independent candidate

`local_ordinary_of_check` combines the receipt with two explicit agreements:
`bindingCheck` compares active `eco`, `fr`, `mo`, and `sb` cells against the
actual source bindings on the installed inputs, and `CoherenceSupport`
reindexes the active source support to the independent local environment.
The comparison evaluates named bindings, not the local CAT verdict. The two
atomicity conclusions use the checked diagonal operands; `sb_rf` lifts a
hypothetical local cycle back along the Event equivalence and contradicts the
installed partial rank. Coherence is the existing installed-root transport.

For SC, active events of the local candidate are explicitly neither SC nor
fences. The source `psc` proof reduces the resolved, prepared definitions:
`[SC]` and the initial `[F & SC]` filter of `fhb` exclude every first endpoint
of `psc_base`, and `psc_f` also requires an SC fence. This proves the source
SC judgement without assuming the installed compiler's PSC cells are the
local ones. The negative control removes PO `(1,2)` in the source environment
and rejects the resulting `sb` disagreement without changing any installed
readout. Flags and UB (including `race`), base admission beyond reused
premises, capture authenticity, and reverse SMT model construction are separate.
