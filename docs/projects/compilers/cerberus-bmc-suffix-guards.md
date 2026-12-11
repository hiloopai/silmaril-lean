# Evaluated reader guards and continuation drops

`TypedBranch.Continuation.eval` walks the selected typed reader source,
not `Branch.Body.walk` or a list of expected action rows. It returns an
ordered action-ID list with evaluated guards, and a drop-continuation bit.
`Chain.Producer.walkWithSuffix` uses that action list in place of the old
caller-supplied suffix actions. It still takes the suffix's raw order as input.

This models the evaluated clauses of Cerberus at
[`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a):
[`z3_e`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1829-L1893),
[`drop_cont_e`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1997-L2059),
and [`do_actions_e`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4858-L4944).

- One evaluated `Eif` condition gives the true-arm mask and its negation.
  Both arms are visited and retained in order. The drop bit is the guarded
  disjunction of the child bits (`eval_branch`). `Esseq` and `Ewseq` mask the
  right child's guards by the negated left drop bit, but disjoin the original
  child drop bits. `Eunseq` concatenates and disjoins. `Ecase` and `End` are
  admitted only when the children emit nothing and never drop, so the
  already well-formed case/choice guards cannot change the result.
- `Esave` forwards the scoped inline expansion's actions and drop. `Erun`
  likewise visits its expansion for actions, but returns **true** for drop
  even if that expansion is pure. `eval_wrapper` and `eval_readerFrame`
  apply the exact return-wrapper parser: with pure scoped expansions, the
  final load's guards are unchanged by the return machinery, the fallback
  save and epilogue emit no actions, and the reader frame drops continuation.
  The latter theorem takes the evaluated non-dropping branch prelude and
  load as subexpression results, not the completed suffix guard list.
- `walkWithSuffix_exact` joins the evaluated suffix back to the arbitrary
  store-prefix theorem. The prefix and suffix use the same path-to-UID and
  leaf-emission maps; the prefix adds true guards and exact ordered edges.

For an actual invocation, scoped UID entries must refer to the correct
owner/expansion with unambiguous keys. Emission entries must be the actual
singleton leaves. The supplied inline map must be the map after the pin's
label lookup, arity check, substitution and inlining; the evaluator does not
prove that prepass. The condition callback abstracts evaluation of the
translated condition in **one** valuation. This is separate from proving
that actual installed SMT terms implement these Boolean clauses. The
existing fixture-specific `GuardBinding.Semantics.Decision` and
`ExactRf.Semantics` connect matched capture terms to a specified loaded
value and guards under their own premises, not arbitrary inline maps.

`tests/cerberus/BmcContinuation.lean` uses the existing independent typed
source and leaf provenance. It derives the sampled condition from the
specified primitive read and checked comparison literal, and compares the
candidate action IDs and activity against the unchanged pre-block receipt.
The continuation UIDs and pure expansion shapes in that test are synthetic:
the receipt has no prepass inline map. An opposite-arm sample and a missing
run UID are separate synthetic controls. The composed empty-prefix check
passes through the reader-only raw order from the skeleton; it does not
validate order generation.

The remaining bridge is to establish the actual scoped inline-map and
condition facts for the admitted suffix, then derive suffix raw order from
`do_po_e` (including effective polarity and continuation lookups). There is
no generation completeness, all-model, or installed SMT parity claim here.
