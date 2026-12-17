# Total safety below a witness and under hereditary closure

[**Neel Krishnaswami**][notice], *ssa-v2*,
`notes/concurrent/total-runs.md` §§9–10. Krishnaswami defined both
relations and proved all 34 theorems in the four source modules.
Silmaril supplies the module split, dependency names, [clients][client]
and checks. The [name table](total-closures-names.tsv) gives the source
and public owner of each declaration.

**Which result goes with which relation?** Pointwise totality
(T↓) permits read-only strengthening with lockset-insensitive
exits and fitting starts. Hereditary totality (T⇓) admits sequencing
and loops with a well-founded variant at one part. Both give
partial validity on runs. No rule or soundness theorem of the
calculus changes in this increment.

## Choosing the witness

Import [`Silmaril.SSA.KrishnaswamiTotalClosures.Thms`][api].
In `SSA.SC.Pool` the parameters include a physical part, names
`D`, a ceiling and a lockset. In `SSA.Ref` the holding also has
an obligation token. The calculus quantifies over the ceilings
and locksets that token allows.

| Reading | What evidence is required? |
| --- | --- |
| [`TotBelow`][trees] | Choose `D₁ ⊇ D` and an upper tree. At `D₁`, prove return refinement and threadwise total safety of that tree with an empty stop post. |
| [`scTotBelow`][calculus] | Prove run validity at `D`. At this holding **one** choice of `D₁` and tree must work for **all** allowed ceilings and locksets. It can vary with the holding and `D`. |
| [`TotCl`][trees] | Give an ordinal stage. Each stage requires run validity and either a total step using a smaller stage, or refinement of a prefix with the same continuation on both sides. The larger reservation supports the continuation. The upper composite belongs to a smaller stage. |
| [`scTotCl`][calculus] | Prove `TotCl` separately at each allowed ceiling and lockset. |

At the calculus interface the inclusions are
`scTot_validAt_below`, `scTotBelow_validAt_cl` and
`scTotCl_validAt_runs`. Both `_sub_leRet` lemmas use W1.
At a part, `TotBelow.totCl` takes **separate** validity at
`D` and monotonicity of the return post in the known names.
`TotCl.induction` exposes both recursive clauses.

## Sequencing and loops (O1)

[`TotCl.bind`][seq] requires W1, persistence of actions, machine
equivariance, no invention of names and permutation stability of
formula semantics. The continuation has finite support in the
entry reservation. Check it for each supported return, exit
lockset, part and enlarged reservation admitted by the first post.
The prefix case uses associativity of bind.

`TotCl.dagger` uses the same machine hypotheses, a supported
body, a return post growing with the names, and a well-founded
decrease. A feedback result must belong to the invariant for
**some** smaller index. The index may depend on the part. The
[client][client] `twoRounds` proves preservation of the part and
lockset for a loop that takes both branches.

This proof needs no common upper tree across the variants.
Compare [uniform iteration](comparisons/uniform-total.md) and
[the covering condition](comparisons/total-variant-loop.md).

## Read-only strengthening (O2)

[`TotBelow.ends_of_ro`][ro] rules out refinement of bottom at a part
with a fitting start. A divergence there would also be exhibited
by the upper tree, contradicting its total safety. The client
`uniqueBound` recovers a unique return supported in `D`.

Use `scTotBelow_roInv` with the two alternatives of read-only
refinement or `scTotBelow_roInvAtR` with a region effect on runs
and `δ.ro`. Supply W1, fitting starts and `NoLockset (L.at γ e)`
for every environment and exit. **The restriction is on the exit
assertion `L`.** Neither the invariant `F'` nor the separating
frame `F` needs this restriction. The witness after strengthening
is an immediate return at the input holding. The client
`strengthenBoth` obtains both closure judgements from ordinary
total safety under these hypotheses.
For exits that inspect the lockset see [Silmaril’s held-lock test and
counterexample](comparisons/total-closure-bounds.md).

When the premise itself is only hereditary, use
`scTotCl_roInv_of_ends`. It requires a return bound at each
admitted input. The source at this pin leaves exclusion of the
bottom alternative for hereditary closure, its closed scheduler
theorem, its calculus rules, and the X5 counterexample outside
these four proofs. The [existing scheduler theorem](krishnaswami-total-runs.md)
uses a threadwise total upper bound. The conclusions here concern
SC and give no new RA adequacy theorem.

## Revisions and checks

Each path table records the full changes from the preceding
revision and SHA-256 of the bytes at the indicated revision.

- From `ddf4dcc1116f105276491c273e51aef94a960449` to
  [`18441d559317ae12b4923737e10daf7ca64b1f30`](delta-total-closures.tsv),
  `SC/Thread/PoolTotBelow` and `SC/Conc/TotBelow` add six definitions
  and 25 theorems.
- At [`60339516e2b6f1faa0aac140207081adfca4c53e`](delta-total-closure-laws.tsv),
  `SC/Thread/PoolTotClSeq` and `SC/Conc/TotBelowRo` add nine theorems.

Both additions are under `lean/SSA/`. The SC root gains imports
at each revision. The older public roots retain their meanings.
In particular the source's `Machine.SafeDTot.validRuns` belongs
to `SSA.Machine.SafeDTotRev`. The calculus uses the designated
model and `SSA.V4b3f8f5b.SC.CEffRegR`, which includes the
three-clause determinacy predicate. See [run effects](krishnaswami-det-runs.md).

```sh
m=Silmaril.SSA.KrishnaswamiTotalClosures.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/total-closures/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/PoolTotDiv.lean
lake env lean --run tests/ssa/total-closures/Owners.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 4 KrishnaswamiTotalClosures
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiTotalClosures/Thms.lean
[trees]: ../../../Silmaril/SSA/KrishnaswamiTotalClosures/Thread/PoolTotBelow/Defs.lean
[calculus]: ../../../Silmaril/SSA/KrishnaswamiTotalClosures/Conc/TotBelow/Defs.lean
[seq]: ../../../Silmaril/SSA/KrishnaswamiTotalClosures/Thread/PoolTotClSeq/Thms.lean
[ro]: ../../../Silmaril/SSA/KrishnaswamiTotalClosures/Conc/TotBelowRo/Thms.lean
[client]: ../../../tests/ssa/total-closures/Client.lean
