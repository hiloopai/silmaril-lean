# Cerberus BMC: raw pre-execution to CAT

This seam starts after action and candidate collection. It adds a [source-shaped list builder](../../Silmaril/Cerberus/Bmc/Preexec/Source/Defs.lean) and a [finite CAT adapter](../../Silmaril/Cerberus/Bmc/PreexecCat/Defs.lean) for [guarded pre-execution](cerberus-bmc-preexec.md). It does not generate bounded C executions or memory witnesses, solve CAT constraints, or invoke SMT.

## Source boundary

At [`rems-project/cerberus@b3e11ea334e95359907d4abf9194f0e7fedc6c6a`, `mk_preexec`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L5418-L5465), the input action list is split by `initial_tid`. With the supplied `prod` as the candidate list, same-thread pairs become `po`; direct parent/child pairs in either orientation become `asw` (orientation follows the candidate, not parenthood). Each dependency candidate list is filtered by endpoint-ID membership in `po`, not merely by same-thread equality. The relation filters neither test guards nor discard initial endpoints. They preserve list order and multiplicity.

`SourceInput.build` implements these filters on IDs. To compare with the source, assume unique action IDs; every order or dependency candidate endpoint must name one of the supplied actions and resolve in the upstream action map to an action with that ID and the same thread as `threadOf`; thread IDs must preserve equality and identify the same initial thread; and `parent` must agree with the direct-parent map on threads used by the filters, including absent entries. Compare the same projected actions and candidate lists, in the same order. These are correspondence premises, not validations performed by the Lean builder. In particular, `order` is not guessed from the action list, and dependencies are not reverse-engineered from guards or labels. The upstream [`do_file` call site](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L5500-L5523) assembles order candidates and obtains dependencies from taint analysis before this boundary.

## CAT boundary

`actionId` indexes `initialActions ++ actions`, and `actionIndex` maps an original ID known to occur in that list back to a `Fin` vertex. They are inverse on this domain when IDs are unique. CAT keeps both partitions, even when an action is inactive or ineligible for extraction. `toEnv` obtains activity by evaluating the Preexec guards in the supplied valuation. Extraction eligibility excludes initial actions and uses a caller mask for any additional hiding; it is independent of activity.

The adapter transfers the five raw primitives (`po`, `asw`, `addr`, `data`, `ctrl`) without activity or visibility tests. The pinned generic driver [asserts those raw relations separately from guards](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L982-L999) and [resolves the corresponding CAT names to those built-ins](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2284-L2314). Other raw relation and set inputs are caller-supplied in the original ID space (subject to CAT's existing computed cases in `Env.baseRel` and `Env.baseSet`). No consistency or source correspondence is asserted for those extras. For a manually supplied `Preexecution`, raw edges should refer to IDs in its two partitions; pairs with unknown endpoints have no corresponding CAT vertices.

The [pointwise theorems](../../Silmaril/Cerberus/Bmc/PreexecCat/Thms.lean) identify CAT activity with Preexec `Active`, primitive membership with `Raw`, and evaluation of a simple primitive binding with `Guarded`. The [regression](../../tests/cerberus/BmcPreexecCat.lean) uses sparse, nonmonotonic IDs, distinguishes raw and guarded membership, checks a retained initial-incident raw edge, and exercises caller-supplied inputs. This is not a claim of equivalence with complete Cerberus executions or reports.

```sh
lake build --no-cache --wfail +Silmaril.Cerberus.Bmc.PreexecCat.Thms \
  +tests.cerberus.BmcPreexecCat +tests.cerberus.BmcPreexec +tests.cerberus.BmcCat
bash scripts/check-layout.sh
```
