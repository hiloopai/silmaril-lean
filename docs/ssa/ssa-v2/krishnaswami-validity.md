# Neel Krishnaswami’s SSA validity proofs

**Neel Krishnaswami** developed *ssa-v2* and the proofs at
`6e048a653d77c3682827cb4f9676d39c2986063a` (16 December 2026).
Silmaril publishes them with his permission. The [notice](../../../NOTICES/KrishnaswamiSSA/README.md)
records the original pin `80df7eaef18731316a51ccf036a32b6eb662b033`
and third-party credits. The [preceding release](krishnaswami-bridge.md)
remains available. Silmaril supplied the module layout, conversions, aliases, counterexample and checked clients.

The [next release](krishnaswami-runs.md) transports validity along the
pool order and gives two standard-heap counterexamples to the converse of H2.

Import [`Silmaril.SSA.KrishnaswamiValidity.Thms`](../../../Silmaril/SSA/KrishnaswamiValidity/Thms.lean)
for the public API. Narrower imports end in `Generic.Thms`, `Models.Thms`,
`SC.Thms` and `RA.Thms`.

- [H2 and the live stop test](#h2-gives-validity-on-pool-runs)
- [B2′ and the machine laws](#which-judgments-change)
- [Converting algebras](#reuse-a-bundled-algebra)
- [Revision and name tables](#compare-the-five-commits)
- [Checks](#recheck)

## H2 gives validity on pool runs

[H2](../../../Silmaril/SSA/KrishnaswamiValidity/Thread/PoolValidSafe/Thms.lean)
takes coinductive safety and **two** monotonicity proofs. Enlarging the
known name set must preserve both the return post `Q` and the stop post `Sp`.
Fixed posts satisfy both premises.

```lean
module

import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms

open SSA Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W Fml X : Type}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

-- Fixed posts are monotone. A thread with empty stop post cannot be at a live stop.
example (Q : Set (X × Part 𝔸 W Fml))
    (h : M.SafeDRev sem (fun _ => Q) (fun _ => ∅) D c p) :
    SC.Pool.ValidRuns M sem (fun _ => Q) (fun _ => ∅) D c p :=
  h.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)

```

[`SSA.SC.Pool.ValidRuns`](../../../Silmaril/SSA/KrishnaswamiValidity/Thread/PoolValid/Defs.lean)
requires support of the initial tree. It quantifies over nominal environments,
larger initial name sets, thread IDs, tables and optional tokens satisfying
`Start`, `StopOk` and `Fits`. Every state reachable by finitely many
pool steps and environment moves must satisfy `OkAt`.

| Clause | Observable at the reached name set |
| --- | --- |
| R-f, `OkAt.nofault` | No thread has a local fault, including a fault hidden by another thread’s resources. |
| R-r, `OkAt.out` | Every outbox entry belongs to the distinguished thread and satisfies `Q`. |
| R-s, `OkAt.stop` | If that thread is **still in the pool at a stop node**, its current part satisfies `Sp`. |

The [client](../../../tests/ssa/krishnaswami/ValidityPool.lean) uses
reflexive reachability at a stop node. After a stop step,
`Step.gone_of_stop` proves the thread absent. R-s does not inspect a
residual part at that point. `KeptS` tracks the distinguished thread’s
own stop post while the pool invariant tracks the token. `keptS_one`
initializes it and `KeptS.reach` preserves it across both kinds of move.

The [independent run triples](comparisons/run-validity.md) instead test a
completed stop and its suffixes. The [standard heap examples](comparisons/natural-order.md)
and [order on fault-free runs](comparisons/no-fault.md) have their own
premises. Importing H2 does not identify these predicates.

[`ValidRuns.mono` and `ValidRuns.conseq`](../../../Silmaril/SSA/KrishnaswamiValidity/Thread/PoolValid/Thms.lean)
enlarge the initial known set and weaken both posts respectively.
Neither requires post monotonicity. `StopOk.anti` handles the token
premise in the opposite direction. H2 gives one implication in partial
mode. It gives no converse, progress, fairness or termination guarantee.

The source is `lean/SSA/SC/Thread/{PoolValid,PoolValidSafe}.lean` at
`32d52321` and `notes/concurrent/invariant-safety.md` §1.1.
The kernel constants live in `SSA.Pool` and `SSA.Machine.SafeDRev`.
The thread headers also export the new `SSA.SC.Pool` names.

## B2′ separates effect laws from action validity

In [`SSA.Ref.Graded.CEffAlg T`](../../../Silmaril/SSA/KrishnaswamiValidity/Conc/EffAlg/Thms.lean),
the predicates and algebraic laws are available before proving that the
machine agrees with the action grades. **The index `T` still fixes a
thread model.** Only the two machine laws move out of the record.

[`e.ActValid`](../../../Silmaril/SSA/KrishnaswamiValidity/Conc/EffGen/Thms.lean)
quantifies over contexts, actions `f` and pure arguments `v`.
`ro_act` requires `I.ReadOnly f` whenever `e.pred .ro (e.act f v)`.
`det_act` requires `I.Deterministic f` under the corresponding `.det`
test. These are one-way implications about the whole action. They do
not certify its specification. The standard table marks only read as
read-only and read, write, allocation and free as deterministic.

```lean
module

import Silmaril.SSA.KrishnaswamiValidity.SC.Thms

open SSA Nom SepAlg
open scoped ProdAlg

namespace SSA.Std

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

example : SC.Graded.EffGens (Ref.EffSemD16.std equivariantD16 noInventD16 Heap.w1 localActD16)
    (specsD16 𝔸) (SC.Std.Graded.eff 𝔸) :=
  SC.Graded.EffGens.std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (Graded.eff 𝔸) (Graded.eff_actValid 𝔸)

end SSA.Std
```

### Which judgments change?

| Use | Public API and conditions |
| --- | --- |
| Form and transform a derivation | [`Ref.Graded.CDer`](../../../Silmaril/SSA/KrishnaswamiValidity/Conc/Rules/Thms.lean), `CDerOn`, `CStep`, `CCtxDer` and their metatheorems accept the new algebra. The [syntax client](../../../tests/ssa/krishnaswami/ValiditySyntax.lean) derives a label pairing without either machine law. The terms, specifications, assertion semantics and rule enumeration are shared. |
| Interpret typing and effects | [`Ref.Graded.CDerOn.valid_std`](../../../Silmaril/SSA/KrishnaswamiValidity/Conc/EffStd/Thms.lean) needs equivariance, no invention, W1, local actions, valid specifications, `ActValid` and exclusion of both effect-replacement rules at `false`. `CDer.valid_std` instead takes an equality satisfying the base laws, effect preservation, determinism soundness and uniformity. The generic soundness theorem can take generator evidence directly. |
| Interpret contextual equality | [`Ref.Graded.CDerOn.eq_sound_pool_thr`](../../../Silmaril/SSA/KrishnaswamiValidity/Conc/EqTEqSound/Thms.lean) also needs sound axioms and the indicated law, determinism and uniformity premises for enabled thread rules. |
| Run on the release-acquire machine | [`RAV.Graded.run_tripleTotal_std`](../../../Silmaril/SSA/KrishnaswamiValidity/RA/Adequacy/Thms.lean) fixes the machine and specifications. It takes `ActValid`, the two exclusions, a closed total typing and initial-state entailment. The [client](../../../tests/ssa/krishnaswami/ValidityEffects.lean) applies it to allocation, a forked write, join, read and free. [Erased triples](../../../Silmaril/SSA/KrishnaswamiValidity/RA/EraseTyped/Thms.lean) use the stuttering property of ghost actions. |

### Reuse a bundled algebra

Silmaril supplies `b.graded` and `b.graded_valid` for
`b : SSA.Ref.CEffAlg9BA T`. Conversely, `e.bundle h` takes
`h : e.ActValid`. Both round trips reduce to the identity.
`Ref.Graded.CEffAlg.exists_bundle_iff` characterizes precisely the image.
The two families of derivations are distinct inductive predicates.

The [standard instance and counterexample](../../../Silmaril/SSA/KrishnaswamiValidity/Std/Eff/Thms.lean)
illustrate the distinction. Krishnaswami proves `Std.Graded.eff_actValid`.
Silmaril’s `Std.Graded.unitActions` keeps the same machine and grades
every base action as the unit. Its algebra laws hold, yet `flip` has
two possible results. `unitActions_not_actValid` rules out a validity
witness. The client proves that no bundled algebra projects to this one.

## Compare the five commits

| Commit | Change relative to the preceding commit |
| --- | --- |
| `3509726e` | B2′ in `lean/SSA/Generic/Calculus/Conc/{EffAlg,EffGen}.lean`. The SC and RA clients supply the new premise. See `notes/concurrent/signature-proposal.md` §1.7. |
| `65316b9c`, `8a058f7b` | CAS and Lean notes respectively. No Lean code changed. |
| `32d52321` | Adds the two SC pool modules and their imports. The [earlier comparison](comparisons/refinement-e62cbca4.md) covers G1–G4 and local faults. |
| `6e048a65` | Aligns the concurrent model, syntax, theorem and Lean notes with `ActValid`. The Lean tree is identical to `32d52321`. |

The Git trees are `8a55c7b04e31d05fd7451c1e2540f72d59c6492c` for
`lean/` and `51a36839acf46ba43a564de0ebb88ee051f0e19b` for `notes/`.
Apply [delta-validity.tsv](delta-validity.tsv) over the
[preceding inventory](krishnaswami-bridge.md#compare-the-twelve-commits).
It lists 26 changed Lean modules, the layout file, eight notes and 62
unchanged files with new headers. A change to the algebra index propagates
through mutually dependent judgments even where the source text is identical.

Look up the longest component prefix in [validity-names.tsv](validity-names.tsv)
before using the preceding tables. The historical `SSA.SC` aliases keep
their earlier meanings. New ones include `SSA.SC.Graded.EffGens`,
`SSA.SC.EqSem.SatGraded` and `SSA.SC.Std.Graded.eff`. The standard
effect definition projects the historical table and shares its algebraic proofs.

## Recheck

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiValidity.Thms
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiValidity.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/ValidityPool.lean
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/ValiditySyntax.lean
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/ValidityEffects.lean
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/krishnaswami/ClosureAudit.lean 709 \
  KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage KrishnaswamiCASUse \
  KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked Krishnaswami599 \
  Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
node tests/ssa/krishnaswami/check_docs.cjs
```

Comparison against Lean 4.34.0 covered **704 imports, 19,192 public types**
(including 11,644 explicit theorems) and **2,861 definition values**.
There are 34 new names and 1,358 new targets for earlier names. The two
fields that left the algebra have moved to `ActValid`. All 1,392 new
implementations are available under their designated headers.

After name translation and the [earlier record conversions](krishnaswami-bridge.md#move-between-signature-and-model-apis),
2,108 types and 450 definition values used kernel definitional equality.
The rest matched structurally. The comparison excludes proof-term identity,
private names and generated helpers. The separate transitive axiom audit
includes private proofs and found only `propext`, `Classical.choice`
and `Quot.sound`.

Among the 699 leaves, Generic exposes all 357 required leaves and 59
additional ones, Models 25 and 47, SC 464 and 15, and RA 460 and 4.
Following actual proof dependencies found only the shared
[codiagonal](krishnaswami-message.md#choose-a-layer-import) outside
the source layers. The separate SC and RA imports resolved all 3,186
and 2,811 required SC spellings, respectively.
