# Concurrent separation logic for Neel Krishnaswami’s SSA

**Neel Krishnaswami** wrote *ssa-v2*, including the concurrent λ_lab
calculus, nominal machines, heap models and original proofs. The reference
is commit `80df7eaef18731316a51ccf036a32b6eb662b033`, tree
`f608b75ea0f8c34a7a320e0a0e6316d376f73f3f`. Silmaril publishes the
adaptation with his permission. See the [notice](../../../NOTICES/KrishnaswamiSSA/README.md),
[third-party provenance](ssa-krishnaswami.md#sources-cited-by-the-development)
and [bibliography](../ssa-v2/papers.md).

## Which contract should a client use?

Import [Silmaril.SSA.CSLAudit.Thms](../../../Silmaril/SSA/CSLAudit/Thms.lean)
for the direct API, institutions, programs, and compatible extensions.
The following smaller imports are independent. Names in this section
are relative to `Silmaril.SSA.SeparationInstitution`.

| Import after `Silmaril.SSA.CSLAudit.` | Contract |
| --- | --- |
| [Rules](../../../Silmaril/SSA/CSLAudit/Rules.lean) | `Concurrent.Region` and `Label` for the actual terms. `Valid` includes effects. The direct equivalents are in `SSA.Ref`. |
| [Heap.Thms](../../../Silmaril/SSA/CSLAudit/Heap/Thms.lean) | Closed programs with arbitrary compatible heap frames. Full ghost scheduler, enabled threads, blocked schedules and completion. |
| [Process.Thms](../../../Silmaril/SSA/CSLAudit/Process/Thms.lean) | Shared-state transition systems over `Silmaril.Logic.Separation.Resource`. Partial and total triples, with a common invariant. |

### Enabled, able to step, and guaranteed to finish

For the standard heap, `Concurrent.valid_heap` discharges the model
premises of the **validity** interpretation with all rules, including
transfer by equality. For equations validity gives two safety statements.
Use `Concurrent.Sem` for the relational reading. A semantic effect
contract alone suffices for the first two results below. The initial
owned heap must meet the precondition with empty tokens and top-level
empty obligations. The whole heap must admit the stated split.

| Evidence | Conclusion |
| --- | --- |
| `Concurrent.RegionEffects.nb_prefix` | At each reachable pool every unfinished thread is enabled. The pool is stuck iff some thread faces a ghost inhale with no resource compatible with that heap. This can happen even while another thread can step. |
| `Concurrent.RegionEffects.nb_iff` | Under `nb`, absence of blocking is equivalent to availability at **every reachable** pool and heap. |
| `Concurrent.partial_nb_can_block w` | The same program has an inhabited partial contract, the effect of return including `nb`, and a blocked run with arbitrary outside heap `w`. Its corresponding total contract is false. |
| `SSA.ClosedPoolSafety.standard_nonblocking`, `standard_progress` | With `nb`, uniform availability suffices. A derivation excluding both equality-to-effect rules also suffices. Bottom and divergence remain possible. |
| `Concurrent.Region.total_prefix` | The main thread returns the empty obligations. In the full ghost machine the framed total contract holds. At every reachable prefix there is no fault, blocking or divergence, the pool is done or can step, and it has a finite completion. No `nb` premise. |

[Closed pool safety](ssa-closed-pool-safety.md) proves the underlying
counterexample and repairs the claim in `notes/concurrent/lean.md` §7
item 7(c)(xi). The first inhale can occupy a cell required by the next.
The original segment predicate allows a different execution as a witness.
The new institutional theorems use that proof and the closed pool results
with semantic premises. Existence of a blocked schedule does **not**
settle T5's separate claim that the set of outcomes is nonempty.

### Same frame, both threads, one shared invariant

[Process.Defs](../../../Silmaril/SSA/CSLAudit/Process/Defs.lean) adds a
least predicate `Must` to the [existing partial semantics](ssa-separation-institution.md).
Each possible step must preserve the frame, restore the bank and leave
a successor with a smaller proof. In every compatible whole state there
must be an exit or a step. Even if exit is possible, *all* further
steps must be well-founded. There is no common finite bound or fairness
assumption. The predicate allows changing frames between steps.

- `must_iff` unfolds the predicate. `must_stable` and `Total.forget`
  recover partial safety. Use `Total.consequence`, `frame`, `seq` and
  `forkJoin` to compose proofs.
- `Stable.forkJoin_prefix` preserves both chosen annotations, the exact
  outside resource and the current bank in **one decomposition** of
  each reachable whole. Take `I s = R.sep (I₁ s) (I₂ s)` to retain
  two bank predicates simultaneously. `Total.forkJoin_prefix` gives the
  two remaining total judgments in that decomposition. Splits need not be unique.
- `Total.completion` gives accessibility for the reversed step relation
  and an actual continuation to an exit at every prefix. Apply
  `Total.forget` and `Triple.sound` for fault freedom and the framed post.
- `total_atomic_iff` adds exactly enabledness to the partial atomic rule.
  `acquire_not_total` exhibits the locked state where the static mutex
  is blocked. This semantics demands independent progress on each side
  of fork/join. Use the native level and obligation discipline for waiting.
- `totalProcessSemantics` interprets the existing sentence syntax.
  `satisfies_iff_must` and `entails_total_frame` apply directly to that
  institution.

These are new Silmaril definitions and proofs. We claim no equivalence
with the native total safety predicate. The structural λ_lab rules adapt
the source statements across the [institutional correspondences](ssa-institution-adapters.md).
`Region.retUnit` and `retVar` derive the returns in either mode.
`Valid.frame_reg` and `frame_lab` preserve both safety and effect
predicates with locality and W1. `Region.roInv` and
`RegionEffects.roInv` preserve an additional assertion on the owned
part while framing another part. No pinned definition is changed.

## Coverage at the reference revision

The baseline for the extensions below is Silmaril `528f49cbdf`.
The complete [section index](../ssa-v2/sections.tsv) gives line ranges.
[Concurrent](../ssa-v2/concurrent.md) and [assertion](../ssa-v2/assertions.md)
ledgers describe individual claims. The following matrix locates the
API, including conditional and negative results. For a pinned topic
`X.Y` read `lean/SSA/X/Y.lean` and import
`Silmaril.SSA.Krishnaswami.X.Y.Thms`. Declarations keep namespace `SSA`.
Braces list topics with a common prefix. Text paths in the table are
relative to `notes/concurrent/` and omit `.md`.

| Text | Pinned topics | Client scope and limits |
| --- | --- | --- |
| README, lean §§1–7, theorems §§6.0–6.5 | [Full import](../../../Silmaril/SSA/Krishnaswami/Thms.lean) and [selected declarations](../ssa-v2/declarations.tsv) | Use theorem premises and the numbered proofs when overview tables differ. The link generator and bibliographic notes carry no additional laws. |
| syntax §§1–2, 3.1–4, 3.13 | Ref.{Assn,Effect,Model}, Conc.{Model,Term,EffAlg,Judg,Rules}, Std.{Sig,Fml,Eff,Thr} | Intrinsic shapes, semantic entailment, formula identity, fractions, levels, effect order and restricted derivations. No complete entailment solver is supplied. |
| syntax §§3.5–10 | Conc.{Valid,ValidTot,Ex,Step,StepTot,EffValid,EffRo} | `Region` and `Label` expose the stoup, products, abstraction/application, value and stoup lets, case, abort, narrowing, consequence, alternatives, existential, sequencing and frame. `fix_part` uses an invariant, `fix_tot` a well-founded equivariant variant. Total inhale requires W2 and availability. Exhale needs determinacy and observe needs functionality. |
| syntax §§3.11–12 | Conc.{Thread,ThreadTot,MetaDerived,Closed}, Std.{Specs,Example,ExampleLock} | Fork, join, detach, newlock, acquire, release, destroy, derived spawn/par. Preserve precision, levels, no held tokens on total transfer, and full permission for destruction. `opFresh` with `Std.allocSpec_valid` allocates. `new` generates a name. Read, write and free have separate specs. |
| proofs-syntax, S1–14 | Conc.{Embed,MetaRen,MetaSubst,MetaStoup,MetaFrame,MetaGen,MetaInv,MetaThen,MetaBeta,MetaEta,MetaEtaVal,MetaDerived}, Std.MetaRewrite | [ConcurrentSyntax](ssa-concurrent-syntax.md) gives erasure, typing preservation and checked failures of expansion, contraction and unrestricted lifting. S4 with arbitrary read-only invariance and unrestricted intermediate typings do not follow from substitution. |
| model §§5.1–4, proofs-machine M0–12 including M6′ | Nom.Restriction, Tree.{Basic,DaggerLaws}, Run.{Compose,Triple,Frame,Iter,Unique,Sim,Behave}, Ghost.{Triples,Comm}, Ref.{GhostLaws,Replace} | One-frame runs, fresh names, invariant and variant loops, deterministic simulation, ghost triples and conditional equations. Keep finite support and locality assumptions. |
| proofs-machine A1–6 | Par.{AlongNom,AlongIter,Merge,GhostAlongHeap,Lock,SafeTotal,SpawnSeq}, Model.{HeapMachine,RAState,RAStep,RAModel,RALock,RARefine} | Moving frames and two-thread execution. Raw release/acquire reads can see older writes. Transport to standard outcomes needs visibility. |
| model §§5.5–7, proofs-safety K1–8 | Thread.{Tok,Obs,Parts,Pool,Run,SafeLaws,SafeDLaws,SafeDTotLaws,World,Total} | `Native.ThreadSafe`, `ThreadTotal`, `ClosedPoolSafety.ThreadSafety` and the progress table above. Keep return/stop distinct and retain support, registry and obligations. |
| model §§5.8–9, proofs-monad G1–6 | Seg.{Elgot,NamesMonad,SegAgree,Res}, Thread.{Bisim,TEq,TEqIter} | [PoolBisim](ssa-pool-bisim.md) gives unbounded comparison for typed trees. Raw divergence need not factor through the unrestricted quotient. No final coalgebra theorem. |
| model §5.10, proofs-pools P0–9 | Thread.{PoolSafe,PoolFrameRun,PoolSync,PoolReplace,PoolHoles,PoolClosed6,PoolAdequacy,PoolBridgeFin,PoolRoCut} | PoolTraces, PoolBisim, ContextHoles and KrishnaswamiExtensions add trace comparisons, unbounded typed equality/order, typed contexts and the token-free converse. Pool equality here does not observe deadlock. |
| equations §§4.1–11, proofs-laws L1, L3, L4 | Conc.{EqCong,EqLaw,EqSem,EqTEqDet,EqPoolLawGhost}, Std.{EqAx,EqTEqEff,EqExample} | `Concurrent.soundOn` takes the law and effect-transfer premises of enabled rules. [DeterministicRule](ssa-deterministic-rule.md) proves the left nonblocking requirement and an extension with restricted soundness. |
| equations §§4.12–14, proofs-laws L2 | Conc.EqPoolGoals, Thread.PoolLawGoals | Three fields proved at the pin. [Later compatible proofs](ssa-krishnaswami-extensions.md) cover join–join and seven detach cases. `Silmaril.SSA.ThreadLaws.forkFork` proves exchange. `Nested.not_poolThreadLaws` refutes the unrestricted package. This leaves typed fork–join, fork-first and fork-past separate. |
| model §§5.11–13, proofs-laws T1, T1′, T2–5 | Conc.{Sound,Closed,EqPool,EqTEqCtx,CtxSound}, Std.{EqPool,EqTEqEff,EqTEqCtx} | [ContextHoles](ssa-context-holes.md) gives unbounded standard inner contextual comparison. Effect transfer through arbitrary pool equality, all thread equations and T5 are separate obligations. |
| theorems §6.4 C0–4 | Ref.Sound, Conc.Sound | Soundness does not give concurrent completeness, full abstraction or arbitrary model morphisms. |

For the companion `notes/lab-assertions-{par,threads,monad,fork}.md`,
see the [integration ledger](../ssa-v2/integration.md). The
[release/acquire bridge](ssa-ra-model-bridge.md) and
`ReleaseAcquire.CAS.total_iff` retain visibility, discharged obligations
and the distinction between advancing turns and infinite retry.
`unfair_poll` rules out unconditional termination. These results do not
certify pthread, SQLite, Sail byte ranges or bulk operations. Those
implementations need their own refinement proofs.

## Reproduce the checks

Use the repository lockfile. The tests are in
[tests/ssa/csl-audit](../../../tests/ssa/csl-audit). No source checkout
is needed for the library, client or transitive axiom audit.

```sh
make check CHECK_TARGETS=+Silmaril.SSA.CSLAudit.Thms
lake env lean -DwarningAsError=true tests/ssa/csl-audit/Client.lean
lake env lean -DwarningAsError=true tests/ssa/csl-audit/Audit.lean
lake env leanchecker --fresh Silmaril.SSA.CSLAudit.Thms
```

With an independent reference checkout at `$SOURCE`, regenerate the
per-declaration table outside the repository.

```sh
set -eu
test "$(git -C "$SOURCE" rev-parse HEAD)" = 80df7eaef18731316a51ccf036a32b6eb662b033
test -z "$(git -C "$SOURCE" status --porcelain --untracked-files=no)"
d=$(mktemp -d)
t="$PWD/tests/ssa/csl-audit"
(cd "$SOURCE/lean" && lake build +SSA +SSA.Std.MetaRewrite &&
  lake env lean "$t/Exports.lean" > "$d/source")
lake env lean -DwarningAsError=true "$t/Exports.lean" > "$d/target"
python3 "$t/compare.py" "$d/source" "$d/target" > "$d/exports.tsv"
sha256sum "$d/exports.tsv"
```

The TSV has 18,157 module/name pairs and 18,116 distinct names from
495 source topics. Its SHA-256 is
`e18d8af514c865aee7ca9c7ae30f380ea0d789cd0451c7874c3c69e487a9fdf5`.
This checks visibility through public imports, including constructors,
instances and projections. It filters Lean's `Name.isInternalDetail`.
For generated equations and simp lemmas without a visible stored entry,
it checks the parent in the individual header and resolves the lemma
in a fresh combined client. This comparison checks names. For type and
body comparisons see the [port audit](../ssa-v2/checks.md). A law projection
takes the law as a premise.
