# Fractional byte ranges in Neel Krishnaswami's concurrent SSA

Neel Krishnaswami authored *ssa-v2* at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[source notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[concurrent coverage ledger](../../../docs/projects/compilers/ssa-v2/concurrent.md).
The interval model and proofs here are new Silmaril extensions.
They leave the reference port and its claims unchanged.

* `lean/SSA/Run/{Defs,Frame}.lean` supplies `SepAlg`, `NomSepAlg` and `star`.
* `lean/SSA/Thread/{FMap,Tok}.lean` supplies `OJoin` and `LCell`. We reuse
  agreement on the payload and addition of positive rational shares. Byte
  assertions set the held flag to false. These cells occupy the state
  component, separate from any actual lock tokens.
* `lean/SSA/Conc/Model.lean` and `lean/SSA/Thread/Obs.lean` supply
  `CAssn`, `liftA` and `liftS_star`. See also `notes/concurrent/syntax.md`
  §§1.6 and 3.8. The lift contributes no tokens and commutes with star.

## Using the rules

Import [Thms](Thms.lean) for the resource algebra or
[Assertions.Thms](Assertions/Thms.lean) for `SSA.Ref.CAssn`.
Open `Silmaril.SSA.RangeCSL`. Addresses are resolved natural numbers,
and the view `v` maps **absolute** addresses to payloads. Pick `BitVec 8`
for bytes or include initialization and provenance in the payload.
The model treats addresses and payloads as discrete under nominal renaming.
It is unsuitable for payloads containing nominal thread or lock names
that must participate in renaming.

* `owns q d n v` denotes exactly the interval `[d,d+n)`. `slice_empty`
  identifies zero bytes with the unit. `split` and `bytes_split` work in
  both directions. `slice_congr` ignores differences outside the range.
  `points_eq` and `bytes_points` allow switching representations.
* `share_split` and `bytes_share` distribute agreeing shares of the
  same span. `overlap` gives agreement and the permission bound at any
  shared address. `disjoint_slices` constructs a join. `nonalias` gives
  the converse for a writer and a separately owned reader, with empty
  spans treated explicitly.
* `Reads` and `Writes` allow ambient ownership. `reads_join`,
  `writes_join`, `reads_subrange` and `writes_subrange` transport
  access. `Agrees` relates owned values to a machine view.
  `patch_frame` preserves the same arbitrary frame, including shared
  readers outside the destination. `patch_subrange` recombines a
  modified subspan with its unchanged prefix and suffix.

These permissions alone do not establish object lifetime, isolation from
unmodelled actions, or pointer validity. In particular empty ownership
does not imply a valid machine pointer.

```sh
lake build --wfail +Silmaril.SSA.RangeCSL.Assertions.Thms
lake env leanchecker --fresh Silmaril.SSA.RangeCSL.Assertions.Thms
```

## Checking cost

One local x86-64 run on the pinned Lean nightly compared client proofs
of `points q d v n = owns q d n v` with symbolic base, share and byte
contents. Each entry is the median elapsed seconds of three fresh Lean
processes with compiled imports. Startup and concurrent build activity
are included. These are indicative timings, not performance thresholds.

| n | One application of points_eq | Explicit byte steps |
| --- | ---: | ---: |
| 8 | 0.708 | 0.764 |
| 128 | 0.696 | 1.117 |
| 512 | 0.980 | 2.269 |
| 2^32 + k, arbitrary k | 0.636 | — |

To reproduce, import `Silmaril.SSA.RangeCSL.Thms` and compare
`exact points_eq q d v n` with a chain starting at `points_eq q d v 0`.
For each numeral i from 0 through n−1 derive the next equality by
`(congrArg (fun P => star P (owns q (d+i) 1 v)) hi).trans (split q d i 1 v).symm`.
Use `maxRecDepth 20000` and `maxHeartbeats 8000000`.
At 512 bytes the generated input sizes were 267 and 71,853 bytes.
The library proof does one induction on the length. Its clients need
one application even when the length is symbolic. No claim is made
about the runtime of executing a byte loop.
