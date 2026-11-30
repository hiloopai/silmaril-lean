# Lean replay under Level 6 toward Level 7 fidelity

The opt-in checker handles the two Level 6 methods used by the original
Level 7 suffix, `CLAUSE.SIMPLE-LIMSPLIT-BLDR` and `CLAUSE.FACTOR-BLDR`.
The input begins with original **8,558** `DEFINE CLAUSE.CASESPLIT` and
its termination proof. The preceding #6495 switch diagnostic also used
8,558 for its separate, ephemeral `SIMPLE-SPLIT-CONTROL`. The ordered
suffix starts from the history at SWITCH 8,557 and checks every record through the exact
Level 7 fidelity VERIFY at **9,389**.
[Audited #6508 export][reference] · [Checked #6495 boundary][boundary]

## Source guards and checked recipes

The Lean codec reads the exact two-element limited-split extras,
including a proper nonempty clause and natural limit. The guard
checks each term and its arities and compares the literal result and
ordered child conclusions. The frontier follows the source branch order
and left reversal. A single nontrivial branch retains the limit, a
two-way split decrements it, and a zero limit returns reverse-done
followed by untouched todo. The splitter recognizes the source's
negative encodings, double negation, complements and obvious terms.
The recursion budget counts remaining syntax along each branch.
[Limited-split definition][limsplit] · [Source guard][split-guard]

Factor reads a well-formed term and a nonempty assignment with
well-formed domain terms in order. The source map accepts a dotted
tail, treats all non-NIL values as true, and uses the first binding of
a repeated key. It factors the IF test before looking it up, and factors
lambda actuals while preserving the body. The guard requires zero
children and compares the exact disjunction of smart-negated bindings
and resulting term equality. [Factor definition][factor] · [Source guard][factor-guard]

The pinned ACL2 `level6-symmetry` image loads the Level 5 builders.
It calls the two original low Level 6 builders and emits untrusted
compact certificates in the predecessor grammar. Their inputs are
local ordinal markers with the original child conclusions. Lean resolves
each marker against the native node's ordered predecessor indices,
checks its formula, and checks every reachable emitted node in the
same context as the event. Within a recipe, shared indices resolve only
after the referenced edges and marker scope have been checked. The
existing Level 5, 4 and 3 lowering and Level 1 checking apply to the
certificates, including their typed extras and context leaves. The
baseline checker uses its exact fact cache and compositional proofs. Every original root must retain its original
conclusion. Source tooling, recipe bytes and graph labels confer no
proof authority.
[Recipe producer](../../tools/milawa/level6-recipes.lsp) ·
[Lean checks](../../opt-in/milawa/Silmaril/Logic/Milawa/Level6/Native/Defs.lean)

`FifthSwitch.graph_derivable` and `restricted_verify_derivable` cover
the expanded graph through the baseline checker. The new
`restricted_define_derivable` covers each ordered termination obligation
under the temporary arity extension, with the axioms and theorems from
before the DEFINE. The formula at 9,389 is exactly
`Staged.fidelity "LEVEL7.PROOFP"` and the driver also checks its
original VERIFY header and path. The theorems use only
`propext`, `Classical.choice` and `Quot.sound`. Their scope is
baseline derivability in the existing contextual model, with its
primitive evaluation and induction conditions.
[Theorems](../../opt-in/milawa/Silmaril/Logic/Milawa/FifthSwitch/Thms.lean)

## Input census

Numbers count distinct compact appeal nodes once per file across the
832 original DEFINE and VERIFY records. The limited-split input
categories below overlap where a clause contains several literal
shapes. They classify the original extras; internal cutoff and
double-negation steps can also arise during recursive splitting.

| Source input | Nodes | First event and preorder node |
| --- | ---: | --- |
| Limited split | 24,053 | 8,558 / 3 |
| Limited split, zero child conclusions | 825 | 8,568 / 172 |
| Limited split, several child conclusions | 4,314 | 8,562 / 158 |
| Limited split, positive IF in original clause | 12,276 | 8,558 / 21 |
| Limited split, negative IF in original clause | 944 | 8,562 / 238 |
| Factor | 5,396 | 8,560 / 22 |
| Factor, NIL binding | 2,698 | 8,560 / 22 |
| Factor, T binding | 2,698 | 8,560 / 24 |

All original limited splits have a positive initial limit. The original
inputs have zero top-level double-negative literals in limited-split
clauses and zero unchanged factors, non-T truthy values, lambda-root
factors, dotted assignments and duplicate keys. Differential tests
exercise these source semantics separately. There are zero
`CLAUSE.SIMPLE-SPLIT-BLDR` appeals of any shape and zero
`CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE` appeals in the original suffix.
The earlier restricted simple-split behavior and fail-closed cutoff
remain in force. [Pinned original inventory][methods]

| Event | Command SHA-256 with LF | Original proof SHA-256 |
| --- | --- | --- |
| 8,558 | `59e76d3fa8af6e92118c0a42d13c1a9fc2d01b43748a8b6d8b153ed2298f9bf0` | `c137185f3b413cf10c41318663b3f796ae042cb56a40e04e4d05d2e7e84927ef` |
| 8,560 | `bdeabf9357a1c4b9c49a56ed2406bce311940438ad048abf298544c9da086d81` | `4d26f8c97b5b4d2e2d187fb7b0b21d8b08729f2a721a9b2f098621306d191d2b` |
| 9,389 | `76a81d90207c6e13bd7add8ae10455def110f41273aabb46c88d3e28779822ca` | `d546a49240ea5fa1adc97ab505d1a52e2578bb59974f390b7ea44450f55f94b7` |

## Reproduce

Use the pinned ACL2 8.7 checkout and its built `level6-symmetry`
image from the [reference generation guide][reference]. For the
separate source differential, use `interface-acl2` from that build. Set `milawa` to that
checkout's `books/projects/milawa` and `audit4` through `audit7` to
the respective source audit directories. The public driver starts
with the pinned seed and checks all earlier admission and switch
records. Set `--level7-through 8560` to target the first two original
proofs. The staged proof paths must match the audited source paths.
The replay retains the two explicit Level 4 repairs at 5,722–5,723.
The missing literal path at 5,722 has its own reference verdict.
[Earlier path evidence][repairs] · [Original event order][order]

```sh
lake --no-cache build --wfail SilmarilMilawa milawa-admission
python3 -I tools/milawa/replay.py \
  --reconstructed "$milawa" --level4-audit "$audit4" \
  --level5-audit "$audit5" --level6-audit "$audit6" --level7-audit "$audit7" \
  --level7-through 9389
```

Run the source differential from the same pinned checkout. The source
producer's expected exit 44 denotes completion. The Lean tests check
the exact guard verdicts and destructive premise, scope, order and
context cases. [Source fixtures](../../tests/milawa/level6-recipes-reference.lsp) ·
[Lean fixtures and axiom audit](../../tests/milawa/Level6Recipes.lean)

```sh
repo="$PWD"
scratch=$(mktemp -d)
export SILMARIL_LEVEL6_FIXTURES="$scratch/fixtures"
(
  cd "$milawa/ACL2/bootstrap/level6"
  status=0
  SBCL_USER_ARGS='--dynamic-space-size 4096' ../../acl2-images/interface-acl2 \
    < "$repo/tests/milawa/level6-recipes-reference.lsp" > "$scratch/acl2.log" || status=$?
  test "$status" = 44
) &&
lake env lean -DautoImplicit=false -DwarningAsError=true \
  --run tests/milawa/Level6Recipes.lean "$scratch/fixtures"
python3 -I tools/milawa/check_level6.py "$milawa" "$audit6"
```

## Measured runs

The linked harness uses the structurally joined #6447 boundary
through 8,545 and rechecks the exact #6495 records 8,546–8,557,
including the fidelity omission and identical-appeal controls. Its
state comparisons cover the ordered arities, axioms, theorems,
definitions and both model flags. Successful checking of the next
records uses this live state. The first bounded checkpoint checked
through 8,575. The original 8,558 DEFINE has 83 appeal nodes and
two limited-split recipes. Its termination roots assert ordinality
of `(RANK CASES)` and the rank decrease for each of the two recursive
calls in source order. The original 8,560 VERIFY has 72 appeal nodes,
one limited-split recipe and two factor recipes.

A baseline-source-graph run with one compact file per event exhausted
the 12 GiB address-space cap at 8,760 after 115.42 s and 10,130,108 KiB
peak RSS. Eight-recipe batches allowed it to check 8,760 and continue
through 9,160. That version exhausted the same cap at 9,161 after
393.51 s and 10,253,264 KiB peak RSS. It emitted 165,324,252 bytes
of recipe data for 9,161 alone. The predecessor-form certificates
cut this to 4,937,184 bytes. The target uses 1,385 limited-split and
226 factor recipes. Across all 832 events the final source producer
emitted 3,994 batches totaling 40,722,873 bytes in 7.47 s with
935,000 KiB peak RSS. The 900 s Lean run keeps the same 12 GiB
virtual-memory cap. The linked run checked all 832 records from 8,558
through 9,389 and matched the exact ordered history at the final
boundary. It took 219.58 s including the rechecked boundary,
with 2,848,980 KiB peak RSS. The former blockers at 8,760 and 9,161
took 12.26 s and 38.78 s respectively. The final fidelity proof
took 26 ms. The warnings-strict build, 30 source guard
differentials, 10 destructive cases and prior Level 6 regression pass.
An additional run rejects the original 8,558 DEFINE with its two
certificates removed and the original 8,560 VERIFY with the two
factor certificates exchanged. The unchanged records pass.
The 40 s public CLI smoke checks from the seed through event 322.
The repository-wide `make check` reaches dependency and library
compilation at its 60 s cap.

The independent standalone replay accepted fidelity 9,389, SWITCH
9,390 and its separate `SPLIT-CONTROL` at 9,391 before EOF. It
keeps the original 8,558 DEFINE in order. The Lean run and its model
contract have independent receipts. [Standalone terminal receipt][standalone]

[reference]: https://github.com/hiloopai/silmaril-lean/blob/b76e1353988e618d4d1622fb9a38fac44a1292d6/docs/projects/milawa-level7-switch.md
[boundary]: https://github.com/hiloopai/silmaril-lean/blob/1873ea36d7c4baabd73734e10884bf66d91b3949/docs/projects/milawa-lean-level6-switch.md
[methods]: https://github.com/hiloopai/silmaril-lean/blob/b76e1353988e618d4d1622fb9a38fac44a1292d6/tools/milawa-bootstrap/level7-methods.tsv
[order]: https://github.com/hiloopai/silmaril-lean/blob/b76e1353988e618d4d1622fb9a38fac44a1292d6/tools/milawa-bootstrap/level7-event-order.tsv
[limsplit]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-limsplit.lisp#L41
[split-guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-limsplit-bldr.lisp#L616
[factor]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/if-lifting/factor.lisp#L40
[factor-guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/if-lifting/factor-bldr.lisp#L545
[repairs]: https://github.com/hiloopai/silmaril-lean/blob/f883fd8e16b011524e6e91ab3aee3a1c7a7d15f6/docs/projects/milawa-level4-switch.md
[standalone]: https://github.com/hiloopai/silmaril-lean/pull/6508#issuecomment-7292452146
