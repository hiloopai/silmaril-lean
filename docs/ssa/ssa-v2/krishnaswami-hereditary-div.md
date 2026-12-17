# Hereditary totality beside a moving observer

[**Neel Krishnaswami**][notice] proved that no finite interaction with a
hereditarily total SC pool can leave a live thread at bottom or start an
infinite run of internal steps. The observer may move and hold locks.
This settles the open-pool question in *ssa-v2*,
`notes/concurrent/total-runs.md` §10.4.2, and supplies the missing
return bound for §10.5. Krishnaswami wrote both proofs at
`0a48f25ba051d6a242a71b95bc0ab562d7694c2e`. Silmaril splits the
headers from the proof bodies and supplies the comparisons and clients.

## Use the result

Import [`Silmaril.SSA.KrishnaswamiHereditaryDiv.Thms`][api].
The [pool theorems][pool] in `SSA.SC.Pool` assume W1, persistence of
every action, equivariance of the machine, no invention of names and
permutation stability of the interpretation of formulas.

| Theorem | Additional evidence | Conclusion |
| --- | --- | --- |
| `StageCl.not_divAt` | [Stages][defs] for every live thread, `Known` and `Fits` beside the observer | No `DivAt` at any observer endpoint |
| `TotCl.not_divAt` | One thread in T⇓, a named `Start` at any larger or equal reservation, `Fits` and `StopOk` for its run token | Same guarantee, even if the thread can stop |
| `TotCl.not_le_bot`, `TotCl.ends_of_ro` | T⇓ with empty stop post and `HasStart` | Bottom is never an upper bound. With read-only refinement on runs, a return is an upper bound. |

No nonblocking hypothesis is needed. Infinite observer activity and
deadlock beside a moving observer are outside the conclusion. The
[threadwise totality theorem](comparisons/krishnaswami-pool-total.md#exclude-autonomous-divergence)
dispenses with the machine and start hypotheses. For a closed
scheduler triple see [Krishnaswami’s earlier end theorem][end].

### Read-only strengthening

Use [`SSA.Ref.scTotCl_roInv`][reg] with hereditary region validity and
the pointwise alternative `r ≤ ret x` for some `x` or `r ≤ ⊥`.
Supply W1, equivariance, no invention, locality of each base action,
fitting starts for each holding of `P`, and `SSA.NoLockset (L.at γ e)`
for every environment and exit. The conclusion keeps the invariant
`F'` and adds the separating frame `F` on both sides, with any
sequencing grade `φ` on the exits. Both `F'` and `F` may inspect
the lockset.

At each supported input, choose a ceiling and lockset allowed by
its obligation token. Refining bottom would force internal divergence
at a fitting start. Eliminating that alternative gives the hypothesis
of [`scTotCl_roInv_of_ends`][earlier]. Run validity puts the return
in the post at *some* lockset. Independence of `L` lets the proof
restore the entry lockset before adding the invariant and frame.

`scTotCl_roInvAtR` obtains the alternative from
[`SSA.V4b3f8f5b.SC.CEffRegR`][eff] and `δ.ro`. It uses only the
tree component of `EffAtR .ro`, which reduces to `SSA.Pool.RoR`.
Neither inference depends on the flag of the equation used by
`eqEffectReg` or `eqEffectLab`. Both are semantic results. They add
no total typing rule and give no soundness induction for the calculus.

## Compare the proofs

Krishnaswami’s `GoodCl.stageCl` forgets the closed invariant’s
held-level and table conditions. Each live thread keeps a hereditary
ordinal stage and a stop post compatible with its token. The
[proof][descent] inducts on the multiset of live stages and then
on the finite path to divergence.

- An observer move preserves the stages. Collecting a return can
  remove only the token of a thread that has already left the pool.
- A total step reduces the multiset, even when a fork leaves two
  smaller stages.
- If any thread admits a prefix replacement, substitute the upper
  prefix under the same continuation. Both pools are sound.
  Enlarging the reservation to include the witness names can permute
  the final observer state. `StageCl.below_divAt` therefore transfers
  divergence to **some** endpoint at smaller stages.

[Silmaril’s independent proof][independent] handles open divergence
and closed blocking in one induction. The [comparison client][compare]
proves `EachTotCl ↔ ∃ rk, StageCl … rk` by choosing stages per live
thread. The one-thread hypotheses agree. The independent `ro_inv`
asks for starts at the empty reservation. Krishnaswami quantifies over
all reservations. `HasStart.any` converts either test to the other.

[Silmaril’s held-lock test][held] starts with [pointwise T↓][closures].
It permits exits that inspect the lockset. It assumes W1 and that
formula parts hold no locks. On `P ∧ F'` it checks for a fitting start
and either no obligation or an allowed lockset with `HeldInv`.
Tracking distinct held levels in the upper tree recovers the entry
lockset. This argument needs the pointwise witness. Our client
applies Krishnaswami’s divergence theorem to the resulting fork/join
proof (G1) and shows why the single-lock counterexample fails
Krishnaswami’s exit condition.

## Source and checks

The [seven-path delta][delta] from
`855e16a92b3a718e5f7d7d28972118c2f2ec1ad8` records SHA-256 at
the new revision. Its Git trees are
`f13e33dc043b86f8d4bf64972922a7cbf1bc25fd` for `lean/` and
`4f34d0b3359602eaa24c2b56cdfdfe70d68f8f00` for `notes/`.
The [declaration index][names] covers all three
definitions and sixteen theorems in `lean/SSA/SC/Thread/PoolTotClDiv.lean`
and `lean/SSA/SC/Conc/TotClRo.lean`. All keep their author names.

We compared the elaborated types and bodies of all 19 declarations
against the original Lean 4.34.0 build. They agree after accounting
for proof aliases, binder names, finite-set union and the released
dependency names (`SSA.Pool`, `SafeDTFRev`, `Sig.BaseDes`, the designated
model and the run effects above). In the original build, five modules
changed between `2cf150ea` and `855e16a9` are transitively imported.
None owns a constant reached from these 19 types and bodies. This
distinguishes the imports from a proof dependency on the equation-rule
change at `a743ddf4` or the renamed corollaries at `48b69ab8`.

The [single-import client][client] provides `afterInteraction`,
`uniqueBound` and `strengthen`. The last needs just one fitting
reservation per input. The [ownership check][owners]
follows types and private bodies and checks each theorem’s forwarding
reference. It rejects dependencies on the concurrent derivation rules.

```sh
set -eu
m=Silmaril.SSA.KrishnaswamiHereditaryDiv.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.KrishnaswamiTotalClosures.Thms \
+Silmaril.SSA.TotalRuns.Hereditary.Thms +Silmaril.SSA.TotalClosureBounds.Thms \
+Silmaril.SSA.KrishnaswamiHereditaryEnd.Thms +Silmaril.SSA.RunCong.Closed.Examples.Thms"
for f in hereditary-div/Client hereditary-div/Comparison total-closures/Client \
         total-closure-bounds/Client total-closures/Hereditary hereditary-end/Client; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "tests/ssa/$f.lean"
done
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/hereditary-div/Owners.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 2 KrishnaswamiHereditaryDiv
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiHereditaryDiv/Thms.lean
[pool]: ../../../Silmaril/SSA/KrishnaswamiHereditaryDiv/Thread/PoolTotClDiv/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiHereditaryDiv/Thread/PoolTotClDiv/Defs.lean
[reg]: ../../../Silmaril/SSA/KrishnaswamiHereditaryDiv/Conc/TotClRo/Thms.lean
[earlier]: ../../../Silmaril/SSA/KrishnaswamiTotalClosures/Conc/TotBelowRo/Thms.lean
[eff]: ../../../Silmaril/SSA/KrishnaswamiDetRuns/Conc/EffOrder/Defs.lean
[descent]: ../../../Silmaril/Proofs/SSA/KrishnaswamiHereditaryDiv/Thread/PoolTotClDiv.lean
[end]: krishnaswami-hereditary-end.md
[closures]: krishnaswami-total-closures.md
[independent]: comparisons/hereditary-end.md
[held]: comparisons/total-closure-bounds.md
[client]: ../../../tests/ssa/hereditary-div/Client.lean
[compare]: ../../../tests/ssa/hereditary-div/Comparison.lean
[owners]: ../../../tests/ssa/hereditary-div/Owners.lean
[delta]: delta-hereditary-div.tsv
[names]: hereditary-div-names.tsv
