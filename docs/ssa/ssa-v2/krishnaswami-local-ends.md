# Local termination and hereditary SC soundness

[**Neel Krishnaswami**][notice] proves the standard soundness theorem
with hereditary validity in the total premises of the induction in
*SSA-v2* at `f103e7f4d8610c940e6caaf04c34d377ca9d05e1`.
**Uniformity at each flag enabling `fixUnif` is the only remaining
rule hypothesis.** The fork laws now derive the local termination
premise where they need it.

Import [`Silmaril.SSA.KrishnaswamiLocalEnds.Thms`][api]. Names below
are relative to `SSA.Vf103e7f4`.

- Apply [`SC.Std.CDerOn.sound_std_totCl hU h`][std] to a derivation
  `h` under the rules `R`. Supply
  `hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif`. A rule set
  excluding arbitrary-map uniformity at both flags discharges this
  without disabling the law schema.
- For a total region use `SC.Std.CDerOn.regT_std_totCl hU h`.
  Its two conclusions give hereditary validity and the effect on
  the order. For a closed program, feed the first to the
  [scheduler theorem][end] with its initial heap and exit conditions.

The [client][client] interprets the allocation and read laws at
either equation flag, then transports the validity of a constant exit
to the allocation/read/free program. From the empty heap, `scheduled`
gives a framed total scheduler triple. The exit reports 7 and
empty owned resources. The scheduler post `Machine.plus (exitPostT post7)`
allows **any physical heap** at result 7, even with no caller frame.
The [closed-program client][alloc] proves both characterizations in
`allocationOwned` and `allocationPhysical`. Postcondition membership
alone does not show which heaps are reachable.
`localTriple` separately exhibits a fitting, satisfying part and
extracts an original total triple for the program there.

## Local termination from a fitting start

The local law (LE) uses the hereditary relation's validity on runs
and [exclusion of divergence][div]. A local tree can lie below a
tree with threads. The proof therefore inducts on steps of the pool
from a fitting state, using accessibility of the converse step
relation. Local actions let it move an outcome under an arbitrary
frame to the frame of that pool.

| Source in `lean/SSA/SC/` | Public interface and premises |
| --- | --- |
| [Thread/PoolLocalEnds][local] | `Sys.acc_of_not_div` gives accessibility. `SC.Pool.safeDTot_of_local_runs` takes a known, fitting single-thread configuration, locality, fault freedom and nondivergence at reachable states, W1, equivariant invariant semantics and no blocked action. Both posts allow everything. |
| [Thread/PoolLocalEnds][local] | `SC.Pool.TotCl.safeDTot_of_local` takes hereditary validity with empty stop post, a fitting start, locality and support of the part. It also uses persistence, equivariance, no invention of names and invariance of the new level function. The conclusion allows any ceiling and lockset and records support at exit. **It need not retain the original return post.** |
| [Thread/PoolStartPart][part] | `SC.Pool.HasStart.of_join` transfers existence of a start to a subpart by placing the complement in a quiet environment. The internal reservation can grow. |
| [Conc/EqPoolRunsFork][fork] | [`Ref.CTotEndsS`][pred] asks for an existential original triple at satisfying parts with a start. Fork-first uses purity and entailment to identify the child assertion. Fork-past uses precision to identify the retained parent part. Without a start both orders hold at that part. |
| [Conc/TotClSound][sound] | `Ref.scTotCl_local_endsS` takes equivariance, no invention, W1, local actions and no blocked action. `Ref.poolTotLaws_totCl` additionally uses the read-only tree law for discard. `satOrderIn_totCl_ofPool` also requires the thread, read-only order and inner laws. |
| [Std/TotCl][std] | `SC.Std.satOrderIn_totCl_std` discharges the law obligations for either flag. Joint soundness uses the [earlier parameterized induction][previous]. |

W1 gives the support of a join as the union of supports. A blocked
action has outcome `some ∅`. An invalid action has outcome `none`.
The proof uses fault freedom to exclude the latter in the local steps.

## A tree with no fitting start

The standard heap cannot satisfy two disjoint full points-to
assertions for the same address. The full free cell of a lock with
that invariant has no fitting start. There, a supported return that
satisfies the post puts bottom below a hereditarily valid tree.
`SC.Std.totCl_bot_no_start_std` gives hereditary validity of bottom
with an unrestricted return post and rules out **every** original
total triple for it. The [`noStart` client][client] also checks
locality and reserves the names of the cell.

The source Lean result is about a **tree at one part**. The
region predicate `SSA.Vaa55df56.Ref.TotClLocalEnds` quantifies over
valid local programs. In `notes/concurrent/invariant-safety.md` §7.12
Krishnaswami sketches a loop with precondition ⊤. Showing validity
at the impossible part alone does not establish validity at ⊤,
which also admits parts with a start. The author increment contains
no Lean region refutation. The soundness proof uses neither the
region sketch nor the obstruction.

## Versions and checks

The [previous soundness interface][previous] at
`aa55df56b101537cecd84b3411535fad12ca07fb` still takes
`TotClLocalEnds`. The intermediate `f24f26931193e267c72decffc2bd25e7b9c6e78e`
changes §7.12 only. At `f103e7f4`, see also
`notes/concurrent/total-runs.md` §10.7 (P6). The list in §9
still mentions the older premise. **The historical `CJudg.Sem`
and the rule set are unchanged.** This theorem interprets the
judgement using `SemIn` and `scRunsTotClSafety`.

The [file inventory][files] gives both increments. The final Lean
tree is `101f87d7a25ec8ca583e84a8331f8a26674ff4df`. The two new
thread imports from `lean/SSA/SC.lean` are reachable from the
[umbrella][api]. The [name map][map] has 17 new declarations,
five stronger signatures and two revised proofs of unchanged
signatures (`Ref.poolLawRuns_forkFirst_ends` and
`Ref.poolLawRuns_forkPast_ends`). Apply it after the
[previous map][aa] by replacing duplicate source keys.
All other declarations keep their earlier owners. The author's
`SafeDTot` uses the `SafeDTotRev` predicate here. Derivations use
`SSA.Va743ddf4.Ref.CDerOn`. The fork-first signature locally
selects the author's nominal instance for the child's unit result.

Silmaril supplies the versioned presentation, clients and
[ownership check][audit]. The check compares the seven revised
signatures with their earlier versions. It follows standard
soundness through both fork laws and the original induction and
rejects a dependence on the all-parts hypothesis.

```sh
m=Silmaril.SSA.KrishnaswamiLocalEnds.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms +Silmaril.SSA.KrishnaswamiHereditaryEnd.Std.TotClEnd.Thms"
t=tests/ssa/local-ends
out=$(mktemp -d)
lake env lean -DwarningAsError=true -DautoImplicit=false -R "$t" -o "$out/Client.olean" "$t/Client.lean"
lake env lean -DwarningAsError=true -DautoImplicit=false --run "$t/Owners.lean"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 5 KrishnaswamiLocalEnds
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" LEAN_NUM_THREADS=1 leanchecker --fresh Client' _ "$out"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiLocalEnds/Thms.lean
[local]: ../../../Silmaril/SSA/KrishnaswamiLocalEnds/Thread/PoolLocalEnds/Thms.lean
[part]: ../../../Silmaril/SSA/KrishnaswamiLocalEnds/Thread/PoolStartPart/Thms.lean
[pred]: ../../../Silmaril/SSA/KrishnaswamiLocalEnds/Conc/EqPoolRunsFork/Defs.lean
[fork]: ../../../Silmaril/SSA/KrishnaswamiLocalEnds/Conc/EqPoolRunsFork/Thms.lean
[sound]: ../../../Silmaril/SSA/KrishnaswamiLocalEnds/Conc/TotClSound/Thms.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiLocalEnds/Std/TotCl/Thms.lean
[previous]: krishnaswami-total-sound.md
[div]: krishnaswami-hereditary-div.md
[end]: krishnaswami-hereditary-end.md
[files]: delta-local-ends.tsv
[map]: ../../../tests/ssa/local-ends/names.tsv
[aa]: ../../../tests/ssa/total-sound/names.tsv
[client]: ../../../tests/ssa/local-ends/Client.lean
[alloc]: ../../../tests/ssa/hereditary-end/Allocation.lean
[audit]: ../../../tests/ssa/local-ends/Owners.lean
