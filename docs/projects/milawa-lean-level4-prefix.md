# Lean replay of the repaired Level 4 prefix

This opt-in replay uses the Level 3 checker installed at event 5,658
in [#6209][parent] and the repaired reference from [#6137 at
`f883fd8e`][reference]. Its last requested record is the original
Level 4 fidelity VERIFY at 6,822, checked with Level 3 active.

## Source inventory

The suffix contains 994 VERIFYs and 170 DEFINEs. Its proof files use
67 tags, including 40 of the 56 Level 3 dispatcher entries. Walking the
compact reader's shared appeal objects counts 7,731,450 distinct appeals
summed over the files. The earliest DEFINE, `BUILD.REFLEXIVITY-LIST`,
already uses 29 methods beyond the original restricted successor and
has two ordered termination roots. The first formerly unsupported tag in
the codec's traversal order is `BUILD.NOT-PEQUAL-NIL-FROM-IFF-T`.
Event 5,660 uses
`BUILD.NOT-NIL-FROM-T` and `BUILD.EQUAL-FROM-PEQUAL` above a baseline
AXIOM. The repaired duplicate VERIFY at 5,723 uses that same pair. The
fidelity proof uses 18 of the formerly absent methods, including both
modus ponens list variants, generic subset and multi-associative expansion.

The literal export reaches a missing file at 5,722,
`Proofs/level4/admit-definition-of-not.proofs`. The second absent literal
file is `Proofs/level4/thm-definition-of-not.proof` at 5,723. The audited
repair changes only those two command paths. Their explicitly named
`Proofs/level4-reconstructed/` files come from the context replay in #6137.
Lean checks the DEFINE and VERIFY in both positions in the repaired
sequence, including the theorem's reconstructed Level 3 appeal.
[Original correspondence and standalone results][reference]

| Artifact | SHA-256 |
| --- | --- |
| #6137 incremental file manifest | `8eabd58ce841d34a47c004db63ac9153c6d6e6423339f45d3b41b58adf1f6796` |
| Literal commands through 6,822 | `2b69a60a5450b1531d338d8f87d1bd7b0e30a7b1ade818877b0f661cca4bc357` |
| Repaired commands through 6,822 | `90e6d82eceac0072d4e58756b5e255d297fba42b547a96158ddd7dc1e122571d` |
| 5,659 DEFINE command | `bdac56878897f40384ea04ef1444fe55c312faf879c4445709e2836b0990ed49` |
| 5,659 ordered termination proof list | `04f9549955926feb4973cf1da06621b88379dcd17579192c1972e14bc82577ce` |
| 5,722 restored proof list | `2e38e77b22c314a449e91fafed92a43826ac6aa403ae6a8acb6cf58239fbaf5d` |
| 5,723 restored proof | `39e9d1549d3500d956c86773316b7fb3112bb2a686ae949ddb37766e460d5abd` |
| 6,822 fidelity VERIFY command | `f9fc9856612d34b0650ba8777f718ed3f39b50fe32e2e56205340e2897b97960` |
| 6,822 fidelity proof | `8fd467bfceb6b2ec340f162b4bb34868568228616b6670e2e450b2a6c1cf8eaa` |

## Guards and checked recipes

The Level 3 dispatcher covers all 56 pinned entries. The first-switch
Level 1 predicates and Level 2 recipes remain the fallback. The five
previous PEQUAL rules retain their replay path. The fixed-shape schema
catalog is compiled from the pinned `defderiv` books, including its
internal proof helpers. The generator reads named source books only
after checking their SHA-256. It translates `:derive`, ordered `:from`
proof inputs, explicit term and formula arity guards, and the supported
`:where` conditions. Repeated names require structural equality.
The compiler uses the generic branch of conditional builders and binds
`@given` to its actual ordered input. One final source annotation in
disjoined IFF transitivity writes `!=`; the emitted formula is the
declared equality proved by the source's final modus ponens call.
[Generator](../../tools/milawa/generate_level3.py) ·
[Source derivations][pequal] · [Proof DSL][deriv]

The four variadic rules have direct typed recognizers and separate graph
recipes. The modus ponens list variants consume the ordered proofs after
the first implication proof and check any common left disjunct.
Generic subset and multi-associative expansion preserve repeated
formulas in the extra lists. The source consumes their cons prefixes.
Generic subset still requires an exact two-element outer tuple.
The recipes build disjunction inclusions, then use checked expansion,
cut, implication merging and modus ponens.
[Variadic algorithms](../../opt-in/milawa/Silmaril/Logic/Milawa/Level3/Variadic/Defs.lean)

The catalog contains schematic instructions. A successful lowering
supplies a graph of candidate steps to the existing checker. That
checker validates every step against its exact ordered children and
context. An emitted axiom or theorem leaf must match a formula from the
current context, and each result must equal the original root claim.
For DEFINE the accepted roots must match the termination obligations
in order. They are checked against the prior theory with the proposed
arity in scope. `Level3.derivable`, `restricted_verify_derivable`
and `restricted_define_derivable` give baseline derivability in their
respective contexts. [Admission theorems](../../opt-in/milawa/Silmaril/Logic/Milawa/SecondSwitch/Thms.lean)

## Replay

Use the pinned toolchain and an external ACL2 tree generated and audited
per #6137. The `--level4-audit` directory is the `audit` action's output.
The Lean wrapper checks the complete literal and repaired stream pins,
the preceding manifests, the visible repair paths and every proof
used by the selected range.

```sh
milawa=/path/to/books/projects/milawa
audit=/path/to/level4-audit
lake --no-cache build --wfail SilmarilMilawa milawa-admission
python3 -I tools/milawa/check_level3.py "$milawa"
python3 -I tools/milawa/replay.py --reconstructed "$milawa" \
  --level4-audit "$audit" --level4-through 6822
```

Regenerate the deterministic schema catalog locally.

```sh
catalog=$(mktemp)
python3 -I tools/milawa/generate_level3.py "$milawa" "$catalog"
cmp "$catalog" opt-in/milawa/Silmaril/Logic/Milawa/Level3/Generated/Defs.lean
```

The source differential suite checks the 56 positive branches and 397
guard and proof cases in total. The cases include wrong claim shape,
changed repeated metavariables, reordered children, unchecked premises,
bad arities and malformed or altered extras. Two additional controls
exercise an internal-only recipe and an unknown tag. The pinned
opt-in build and the 233 Level 2 cases passed. The public sequential
launcher staged the inputs and checked through event 431 in a
30-second smoke.

The bounded native run checked all 1,164 repaired records through the
fidelity VERIFY at 6,822. It reused #6209's checked seed-to-5,658 history
and joined all 64 suffix ranges by structural comparison of arities,
axioms, theorems, definition bodies and rule flags. The run took 425.46
seconds with at most eight workers and 21.15 GiB sampled aggregate peak
RSS. The largest individual process used 6,746,636 KiB at event 6,529,
which took 229.63 seconds. Event 6,695 had the most distinct input
appeals, 923,918, and finished in 205.75 seconds at 6,445,044 KiB.
The bounds were 420 seconds and 12 GiB address space per worker, with
an 18-minute overall wall limit and a 48 GiB aggregate sampled RSS guard.

The differential suite also fixed an unused recipe,
`BUILD.DISJOINED-PEQUAL-NIL-FROM-NEGATIVE-LIT`, while the range run was
underway. The method occurs zero times in the corpus and has no incoming
recipe calls. The final build repeated the initial 5,659–5,665 range,
both repaired events and the fidelity proof. The measured replay ends
with Level 3 active.

[parent]: https://github.com/hiloopai/silmaril-lean/pull/6209
[reference]: https://github.com/hiloopai/silmaril-lean/blob/f883fd8e16b011524e6e91ab3aee3a1c7a7d15f6/docs/projects/milawa-level4-switch.md
[pequal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp
[deriv]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp
